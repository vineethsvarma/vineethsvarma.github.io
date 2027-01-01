import Lean
open Lean Meta

/-! # The structure of a proof, as data for a figure

Prints everything that the proof figures page (https://vineethsvarma.github.io/simulators/proof-figures/) needs
to draw the proof of a theorem. Run it in a built Lean project:

`lake env lean --run ProofGraph.lean <module> <theorem> [<theorem>...] [--notation <file>]`

Without `--notation` it uses the `notation.json` in the same folder or the one of GameTheoryLib,
if there is one. -/

/-! ## Equations

Turn Lean terms into TeX. Standard logic and arithmetic are built in, and the symbols of the
library come from `notation.json`. `¦` marks the places where a line may be broken,
and `‖` those to use only when a piece is still too long. -/

structure Style where
  table : Json
  /-- The library whose names may be written out. -/
  root : Name
  /-- Readable names for predicates without a symbol. -/
  predicate : Name → String

def greek : List (Char × String) :=
  [('α',"alpha"),('β',"beta"),('γ',"gamma"),('δ',"delta"),('ε',"varepsilon"),('η',"eta"),('θ',"theta"),
   ('κ',"kappa"),('μ',"mu"),('ν',"nu"),('π',"pi"),('ρ',"rho"),('σ',"sigma"),('τ',"tau"),('φ',"varphi"),
   ('ψ',"psi"),('ω',"omega"),('Φ',"Phi"),('Ψ',"Psi"),('ι',"iota"),('λ',"lambda"),('χ',"chi"),('ξ',"xi"),('ζ',"zeta"),('Δ',"Delta"),('Γ',"Gamma"),('Ω',"Omega")]

def texName (n : Name) : String :=
  let s := n.eraseMacroScopes.toString
  match s.toList with
  | [c] => match greek.lookup c with
    | some g => "{\\" ++ g ++ "}"
    | none => s
  | c :: '\'' :: rest => if rest.all (· == '\'') then
      (match greek.lookup c with
        | some g => "{\\" ++ g ++ "}"
        | none => c.toString) ++ "'" ++ String.ofList rest
    else "\\mathit{" ++ s.replace "_" "\\_" ++ "}"
  | _ => "\\mathit{" ++ s.replace "_" "\\_" ++ "}"

def explicitArgs (e : Expr) : MetaM (Array Expr) := do
  let info ← getFunInfoNArgs e.getAppFn e.getAppNumArgs
  let mut r := #[]
  for i in [0:e.getAppNumArgs] do
    if (info.paramInfo[i]?.map (·.isExplicit)).getD true then r := r.push e.getAppArgs[i]!
  return r

def paren (b : Bool) (s : String) : String := if b then "(" ++ s ++ ")" else s

/-- A letter for a bound variable of type `d`, different from all letters in use. -/
def freshLetter (n : Name) (d : Expr) : MetaM Name := do
  let taken := (← getLCtx).foldl (fun s d => s.insert d.userName.eraseMacroScopes) ({} : NameSet)
  let named := !n.hasMacroScopes && !n.isAnonymous
  if named && !taken.contains n then return n
  let index ← if named then pure (n == `i || n == `j) else match d with
    | .fvar f => do pure ((← f.getUserName) == `N)
    | _ => pure false
  let letters := if index then [`i, `j, `k, `l] else [`x, `y, `z, `w, `v]
  return (letters.find? (!taken.contains ·)).getD `t

/-- Give letters to the variables without a name at the start of `∀ …`. -/
partial def nameBinders (e : Expr) (used : List Name) : MetaM Expr := do
  let .forallE n d b bi := e | return e
  let taken := (← getLCtx).foldl (fun s d => s.insert d.userName.eraseMacroScopes) ({} : NameSet)
  let n := if n.hasMacroScopes then
      ([`x, `y, `z, `w].find? fun l => !taken.contains l && !used.contains l).getD `t else n
  return .forallE n d (← nameBinders b (n :: used)) bi

/-- Apply `f` to a fresh variable. -/
def binder1 (f : Expr) (k : Expr → Expr → MetaM String) : MetaM String := do
  let .forallE n d _ _ ← whnf (← inferType f) | throwError "not a function: {f}"
  let n ← match f.consumeMData with
    | .lam m .. => if m.hasMacroScopes then freshLetter m d else pure m
    | _ => freshLetter n d
  withLocalDeclD n d fun x => k x (mkApp f x).headBeta

/-- Apply `f` to fresh variables until it is no longer a function. -/
partial def applyAll (f ty : Expr) (xs : Array Expr) (k : Array Expr → Expr → MetaM (String × String)) :
    MetaM (String × String) := do
  match ← whnfCore ty with
  | .forallE n d b _ =>
      let n ← match f.consumeMData with
        | .lam m .. => if m.hasMacroScopes then freshLetter m d else pure m
        | _ => freshLetter n d
      withLocalDeclD n d fun x => applyAll (mkApp f x).headBeta (b.instantiate1 x) (xs.push x) k
  | _ => k xs f

/-- Whether `s` is one group in parentheses. -/
def isGroup (s : String) : Bool := Id.run do
  unless s.startsWith "(" && s.endsWith ")" do return false
  let mut depth : Int := 0
  let cs := s.toList
  let mut i := 0
  for c in cs do
    i := i + 1
    if c == '(' then depth := depth + 1
    if c == ')' then depth := depth - 1
    if depth == 0 && i < cs.length then return false
  return true

def fill (tpl : String) (args : Array String) : String := Id.run do
  let mut s := tpl
  for i in [0:args.size] do
    let a := args[i]!
    if isGroup a then s := s.replace s!"(#{i})" a
    s := s.replace s!"#{i}" a
  return s

-- Precedence levels: 0 quantifier, 1 implication, 2 or, 3 and, 4 relation, 5 sum, 6 product, 9 atom.
mutual
partial def tex (st : Style) (e : Expr) (p : Nat := 0) : MetaM String := do
  let e := e.consumeMData
  let e := e.headBeta
  let bin (q : Nat) (op : String) (a b : Expr) (brk := true) : MetaM String := do
    return paren (p > q) s!"{← tex st a (if q == 5 then 5 else q + 1)}{if brk && p == 0 then (if q == 4 then "‖" else "¦") else ""}{op}{← tex st b (if q == 2 || q == 3 then q else q + 1)}"
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``And, #[a, b] => bin 3 "\\;\\wedge\\;" a b
  | some ``Or, #[a, b] =>
      return paren (p > 2) s!"{← tex st a 3}{if p == 0 then "¦" else ""}\\;\\vee\\;{← tex st b 4}"
  | some ``Iff, #[a, b] => bin 1 "\\iff " a b
  | some ``Not, #[a] =>
      if a.isAppOf ``Exists then
        return paren (p > 0) ("\\nexists" ++ ((← tex st a).drop "\\exists".length).toString)
      return s!"\\neg {← tex st a 9}"
  | some ``Eq, #[_, a, b] => bin 4 "= " a b
  | some ``Ne, #[_, a, b] => bin 4 "\\ne " a b
  | some ``LT.lt, #[_, _, a, b] => bin 4 "< " a b
  | some ``LE.le, #[_, _, a, b] => bin 4 "\\le " a b
  | some ``GT.gt, #[_, _, a, b] => bin 4 "> " a b
  | some ``GE.ge, #[_, _, a, b] => bin 4 "\\ge " a b
  | some ``HAdd.hAdd, #[_, _, _, _, a, b] => bin 5 "+" a b false
  | some ``HSub.hSub, #[_, _, _, _, a, b] => bin 5 "-" a b false
  | some ``HMul.hMul, #[_, _, _, _, a, b] => bin 6 "\\," a b false
  | some ``HDiv.hDiv, #[_, _, _, _, a, b] => return s!"\\frac\{{← tex st a}}\{{← tex st b}}"
  | some ``Neg.neg, #[_, _, a] => return paren (p > 5) s!"-{← tex st a 6}"
  | some ``Membership.mem, #[_, _, _, s, x] => bin 4 "\\in " x s
  | some ``OfNat.ofNat, #[_, n, _] => tex st n p
  | some ``Nat.cast, #[_, _, a] => tex st a p
  | some ``ite, #[_, c, _, a, b] =>
      if (← tex st a) == "1" && (← tex st b) == "0" then return s!"\\mathbf 1[{← tex st c}]"
      return s!"(\\text\{if }{← tex st c}\\text\{ then }{← tex st a}\\text\{ else }{← tex st b})"
  | some ``Exists, #[_, f] => lambdaTelescope f fun xs b => do
      if h : xs.size = 1 then
        let x := xs[0]
        if b.isAppOfArity ``And 2 then
          if ← boundOn x b.appFn!.appArg! then
            return quant "exists" (← tex st b.appFn!.appArg! 4) (← tex st b.appArg!) p
        let rest ← tex st b
        return quant "exists" (← member st x) rest p
      return ← fallback st e
  | some c, args =>
      match args, c.toString with
      | #[_, _, x], "Subtype.val" => tex st x p
      | #[_, s], "Set.Elem" => tex st s p
      | #[_, _, _, _, f, x], "DFunLike.coe" => return s!"{← tex st f 9}({← tex st x})"
      | #[_, _, _, _, f], "DFunLike.coe" => tex st f p
      | #[_, _, _, s, f], "Finset.prod" => big st "\\prod" (some s) f p
      | #[_, _, _, f], "iSup" => big st "\\sup" none f p
      | #[_, _, _, f], "iInf" => big st "\\inf" none f p
      | #[_, f], "Sigma" => binder1 f fun x b => do return s!"\\textstyle\\bigsqcup_\{{← tex st x}} {← tex st b}"
      | #[_, f], "setOf" | #[_, f], "Set.mk" | #[_, f], "Set.ofPred" => binder1 f fun x b => do
          return s!"\\\{{← tex st x}\\mid {← tex st b 1}\\}"
      | #[t, _], "Finset.univ" => tex st t 9
      | #[t], "Set.univ" => tex st t 9
      | #[_, _, f], "Set.range" => binder1 f fun x b => do
          return s!"\\\{{← tex st b}:{← member st x}\\}"
      | #[_, _, f, i, a], "Function.update" | #[_, _, _, f, i, a], "Function.update" => return s!"({← tex st a},{← tex st f}_\{-{← tex st i}})"
      | #[_, _, s, f], "Set.pi" => do
          if (s.getAppFn.constName?.map Name.toString) == some "Set.univ" then
            binder1 f fun x b => do return s!"\\textstyle\\prod_\{{← tex st x}} {← tex st b}"
          else fallback st e
      | _, "Fintype.piFinset" => binder1 args.back! fun x b => do
          return s!"\\prod_\{{← tex st x}} {← tex st b}"
      | _, "Convexity.StdSimplex.iConvexComb" | _, "Convexity.iConvexComb" => do
          let ex ← explicitArgs e
          unless ex.size == 2 do return ← fallback st e
          binder1 ex[1]! fun x b => do
            return paren (p > 6) s!"\\mathbb E_\{{← tex st x}\\sim {← tex st ex[0]!}}\\,{← tex st b 6}"
      | #[_, _, _, s, f], "Finset.sum" => big st "\\sum" (some s) f p
      | #[_, _, _, s, f], "Finset.biUnion" => big st "\\bigcup" (some s) f p
      | _, _ =>
      if let some n := e.rawNatLit? then return toString n
      if c == ``Nat then return "\\mathbb N"
      if c.toString == "Real" then return "\\mathbb R"
      application st c e
  | none, _ =>
  if let some n := e.rawNatLit? then return toString n
  match e with
  | .fvar f =>
      -- Two variables with one name would make the formula wrong, so give up on it.
      let d ← f.getDecl
      let n := d.userName.eraseMacroScopes
      if (← getLCtx).any fun d' => d'.index > d.index && d'.userName.eraseMacroScopes == n then
        throwError "two variables named {n}"
      return texName n
  | .app .. =>
      let f := e.getAppFn
      unless f.isFVar do return ← fallback st e
      -- Sequences and profiles get indices, other functions get parentheses.
      let ty ← whnfR (← inferType f)
      let idx := match ty with
        | .forallE _ d b _ => b.hasLooseBVars || d.isConstOf ``Nat || d.isAppOf ``Fin
        | _ => false
      if !idx && (← whnfR (← inferType e)).isForall && !(← inferType (← inferType e)).isProp then
        return ← binder1 e fun x b => do return s!"{← tex st x}\\mapsto {← tex st b}"
      let args ← e.getAppArgs.mapM (tex st ·)
      let as := ",".intercalate args.toList
      let fn ← tex st f
      return if idx then fn ++ "_{" ++ as ++ "}" else fn ++ (if isGroup as then as else "(" ++ as ++ ")")
  | .forallE .. => forallBoundedTelescope e (some 1) fun xs b => do
      let x := xs[0]!
      let ty ← inferType x
      if ← isProp ty then
        return paren (p > 1) s!"{← tex st ty 2}{if p == 0 then "¦" else ""}\\implies {← tex st b}"
      if !(← isProp b) then  -- a type of functions
        return s!"\\textstyle\\prod_\{{← tex st x}} {← tex st b}"
      if b.isForall then
        let bound ← forallBoundedTelescope b (some 1) fun ys c => do
          let h ← inferType ys[0]!
          if (← isProp h) && (← boundOn x h) then
            return some (quant "forall" (← tex st h 4) (← tex st c) p)
          return none
        if let some s := bound then return s
      let (vars, rest) ← quantifiers st e
      return quant "forall" vars rest p
  | .lam .. => lambdaTelescope e fun xs b => do
      -- `i ↦ x_i` is `x`, also when `x_i` is seen as an element of a larger set.
      let b' := if (b.getAppFn.constName?.map Name.toString) == some "Subtype.val" then b.appArg! else b
      if b'.isApp && xs.size == 1 && b'.appArg! == xs[0]! && b'.appFn!.isFVar then return ← tex st b'.appFn!
      return s!"{",".intercalate (← xs.toList.mapM (tex st ·))}\\mapsto {← tex st b}"
  | .sort _ => return "\\text{type}"
  | _ => fallback st e

/-- `∀ i: ∀ a: _` reads better as `∀ i, a: _`. -/
partial def quant (q vars rest : String) (p : Nat) : String :=
  paren (p > 0) <| if rest.startsWith s!"\\{q}\\," then
    s!"\\{q}\\,{vars},\\,{(rest.drop (q.length + 3)).toString}" else s!"\\{q}\\,{vars}{sep p}{rest}"

partial def sep (p : Nat) : String := if p == 0 then ":‖\\;" else ":\\;"

/-- `∀` over several variables, grouped by their type. -/
partial def quantifiers (st : Style) (e : Expr) : MetaM (String × String) := do
  let rec count (e : Expr) (k : Nat) : MetaM Nat := do
    match e with
    | .forallE .. => forallBoundedTelescope e (some 1) fun xs b => do
        if (← isProp (← inferType xs[0]!)) then return k
        count b (k + 1)
    | _ => return k
  forallBoundedTelescope (← nameBinders e []) (some (← count e 0)) fun xs b => do
    let mut groups : Array (String × Array String) := #[]
    for x in xs do
      let t ← typeTex st (← inferType x)
      let v ← tex st x
      match groups.back? with
      | some (t', vs) => if t' == t then groups := groups.pop.push (t, vs.push v) else groups := groups.push (t, #[v])
      | none => groups := groups.push (t, #[v])
    return (",\\,".intercalate (groups.toList.map fun (t, vs) => ",".intercalate vs.toList ++ t), ← tex st b)

/-- `∈ T`, or `< n` for an index below `n`. -/
partial def typeTex (st : Style) (ty : Expr) : MetaM String := do
  if ty.isAppOfArity ``Fin 1 then return s!"<{← tex st ty.appArg!}"
  if (ty.isAppOfArity `Finset 1) || (ty.isAppOfArity `Set 1) then return s!"\\subseteq {← tex st ty.appArg! 9}"
  let w ← whnfR ty
  -- Say nothing about plain functions, such as a path; the formula shows how they are used.
  if let .forallE _ _ b _ := w then
    if !b.hasLooseBVars then return ""
  return s!"\\in {← tex st ty 9}"

partial def member (st : Style) (x : Expr) : MetaM String := do
  return s!"{← tex st x}{← typeTex st (← inferType x)}"

/-- Is this a bound such as `n < c` on the variable itself? -/
partial def boundOn (x b : Expr) : MetaM Bool := do
  let c := b.getAppFn.constName?
  if c == some ``Membership.mem then return b.getAppArgs[4]? == some x
  return (c == some ``LT.lt || c == some ``LE.le || c == some ``GT.gt || c == some ``GE.ge) &&
    b.getAppArgs[2]? == some x

partial def big (st : Style) (op : String) (s? : Option Expr) (f : Expr) (p : Nat) : MetaM String := do
  binder1 f fun v b => do
    let x ← tex st v
    -- Say where the variable ranges only if this is not every value of its type.
    let whole := do
      let t ← typeTex st (← inferType v)
      return if t.startsWith "\\subseteq" then x ++ t else x
    let range ← match s? with
      | none => whole
      | some s => match (s.getAppFn.constName?.map Name.toString).getD "", s.getAppArgs with
        | "Finset.univ", _ => whole
        | "Finset.range", #[n] => pure s!"0\\le {x}<{← tex st n}"
        | "Finset.filter", #[_, q, _, _] => pure s!"{x}:\\,{← tex st (mkApp q v).headBeta 4}"
        | _, _ => pure s!"{x}\\in {← tex st s}"
    return paren (p > 6) s!"{op}_\{{range}} {← tex st b 6}"

partial def application (st : Style) (c : Name) (e : Expr) : MetaM String := do
  let args ← explicitArgs e
  let env ← getEnv
  let strs ← args.mapM (tex st ·)
  let plain := (args[0]?.map (·.consumeMData.isFVar)).getD true
  if let .ok entry := st.table.getObjVal? c.toString then
    let get (k : String) := (entry.getObjValAs? String k).toOption
    let all ← e.getAppArgs.mapIdxM fun i a => do
      if (((get "tex").getD "").splitOn s!"@{i}").length > 1 then tex st a else pure ""
    -- `texOf` names the game when it is not just a variable.
    let some t := (if plain then none else get "texOf") <|> get "tex" | return ← fallback st e
    let fillAll (t : String) := Id.run do
      let mut t := fill t strs
      for i in [0:all.size] do t := t.replace s!"@{i}" all[i]!
      return t
    let used := (List.range 9).filter fun i => (t.splitOn s!"#{i}").length > 1
    if used.all (· < args.size) then
      let extra := args.size - (used.foldl (fun m i => max m (i + 1)) 0)
      if t.contains '#' && extra > 0 && (get "arity").isNone then
        return s!"{fillAll t}({",".intercalate (strs.extract (args.size - extra) args.size).toList})"
      return fillAll t
    if args.size == 1 then
      if let some f := (if plain then none else get "fnOf") <|> get "fn" then return fillAll f
    return ← binder1 e fun x b => do return s!"{← tex st x}\\mapsto {← tex st b}"
  let ty ← whnfR (← inferType e)
  let inLib := (env.getModuleIdxFor? c).any fun i => st.root.isPrefixOf env.header.moduleNames[i.toNat]!
  unless inLib do return ← fallback st e
  -- Proofs among the arguments say nothing in a formula.
  let mut shown := #[]
  for a in args do unless ← isProof a do shown := shown.push a
  let isStruct (a : Expr) : MetaM Bool := do
    return ((← whnfR (← inferType a)).getAppFn.constName?.map (isStructure env)).getD false
  let name := c.getString!.replace "_" "\\_"
  if ty.isProp && c.getString!.startsWith "Is" && shown.size > 0 then
    let owner ← if shown.size > 1 && (← isStruct shown[0]!) then pure (some shown[0]!) else pure none
    let subj ← (if owner.isSome then shown.extract 1 shown.size else shown).mapM (tex st ·)
    let subj := if subj.size == 1 then subj[0]! else s!"({",".intercalate subj.toList})"
    let of_ ← match owner with
      | some o => if o.consumeMData.isFVar then pure "" else pure s!"\\text\{ of }{← tex st o}"
      | none => pure ""
    return s!"{subj}\\text\{ is {st.predicate c}}{of_}"
  if shown.isEmpty then return s!"\\mathrm\{{name}}"
  return s!"\\mathrm\{{name}}({",".intercalate (← shown.mapM (tex st ·)).toList})"

/-- Lean code for everything without a rule. -/
partial def fallback (_ : Style) (e : Expr) : MetaM String := do
  let s := ((← ppExpr e).pretty 100000)
  let esc := String.join (s.toList.map fun c =>
    if c == '_' || c == '{' || c == '}' || c == '#' || c == '%' || c == '&' then "\\" ++ c.toString else c.toString)
  return s!"\\texttt\{{esc}}"
end

/-- `term ⟺ body` for a predicate, `term = body` for another definition, `assumptions ⟹ conclusion`
for a theorem. Also gives the assumptions made through type classes. -/
def equation (st : Style) (n : Name) (info : ConstantInfo) : MetaM (String × Array (String × String)) := do
  let classes (xs : Array Expr) : MetaM (Array (String × String)) := do
    let mut r := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      if d.binderInfo.isInstImplicit then
        -- Also `∀ i, Finite (A i)`.
        let one ← forallTelescope d.type fun _ t => do
          let some c := t.getAppFn.constName? | return none
          unless t.getAppNumArgs > 0 do return none
          return some (c.toString, ← tex st t.getAppArgs[0]!)
        if let some one := one then r := r.push one
    return r
  match info with
  | .inductInfo v => do
      -- A property given by several conditions.
      unless isStructure (← getEnv) n do return ("", #[])
      forallTelescope v.type fun xs s => do
        unless s.isProp do return ("", #[])
        let t := mkAppN (.const n (v.levelParams.map .param)) xs
        let names := getStructureFields (← getEnv) n
        let conds ← withLocalDeclD `h t fun h => names.mapM fun f => do
          tex st (← inferType (← mkAppM (n ++ f) #[h])) 1
        return (s!"{← tex st t 1}¦:\\iff " ++ "¦\\;\\wedge\\;".intercalate conds.toList, ← classes xs)
  | .defnInfo v => lambdaTelescope v.value fun xs body => do
      -- Recursion, pattern matching and choice have no short formula.
      let env ← getEnv
      if (body.find? fun e => e.isConst && (["brecOn", "rec", "choose", "casesOn", "_f"].contains e.constName!.getString! ||
          isMatcherCore env e.constName!)).isSome then return ("", #[])
      let term := mkAppN (.const n (v.levelParams.map .param)) xs
      let op := if ← isProp body then ":\\iff " else ":= "
      -- A structure given by its fields: one equation for each field.
      if let .const c _ := body.getAppFn then
        if let some (.ctorInfo ci) := (← getEnv).find? c then if c.getRoot == st.root then
          let fields := body.getAppArgs.extract ci.numParams body.getAppNumArgs
          let mut eqs := #[]
          for h : i in [0:fields.size] do
            if ← isProof fields[i] then continue
            let s ← applyAll fields[i] (← inferType fields[i]) #[] fun ys b => do
              let lhs ← mkAppM ((getStructureFields (← getEnv) ci.induct)[i]!.append .anonymous |> (ci.induct ++ ·)) (#[term] ++ ys)
              return (← tex st lhs, ← tex st b)
            if s.1 != s.2 then eqs := eqs.push s!"{s.1}:= {s.2}"
          return (s!"{← tex st term}:¦\\;" ++ ",¦\\;".intercalate eqs.toList, ← classes xs)
      return (s!"{← tex st term 1}¦{op}{← tex st body}", ← classes xs)
  | .thmInfo v => forallTelescope v.type fun xs b => do
      let mut hyps := #[]
      for x in xs do
        let d ← x.fvarId!.getDecl
        if !d.binderInfo.isInstImplicit && (← isProp d.type) then hyps := hyps.push (← tex st d.type 1)
      let c ← tex st b
      -- Name an object that the statement is about even if the formula would not mention it.
      for x in xs do
        let d ← x.fvarId!.getDecl
        if d.binderInfo.isExplicit && !(← isProof x) then
          let used ← xs.anyM fun y => do return y != x && (← isProof y) && (← inferType y).containsFVar x.fvarId!
          if !used && !b.containsFVar x.fvarId! && (← whnfR d.type).getAppFn.isConst then
            hyps := #[← member st x] ++ hyps
      return (if hyps.isEmpty then c else ",¦\\;".intercalate hyps.toList ++ "¦\\implies " ++ c, ← classes xs)
  | _ => return ("", #[])

/-! ## Proof structure -/

structure Ctx where
  env : Environment
  root : Name

def Ctx.modOf (c : Ctx) (n : Name) : Name :=
  match c.env.getModuleIdxFor? n with
  | some i => c.env.header.moduleNames[i.toNat]!
  | none => .anonymous

def Ctx.inLib (c : Ctx) (n : Name) : Bool := c.root.isPrefixOf (c.modOf n)

/-- Constants of a declaration; for an inductive type this includes the fields. -/
def constsOf (env : Environment) (info : ConstantInfo) : NameSet :=
  match info with
  | .inductInfo v => v.ctors.foldl (init := v.type.getUsedConstantsAsSet) fun s c =>
      match env.find? c with
      | some i => s ++ i.type.getUsedConstantsAsSet
      | none => s
  | _ => info.getUsedConstantsAsSet

/-- Why a library declaration gets no box of its own, or `none` if it gets one. -/
def hiddenWhy? (n : Name) (info : ConstantInfo) : MetaM (Option String) := do
  if isPrivateName n then return some "private"
  if (← isAutoDeclOrPrivate_Internal n) || (← findDeclarationRanges? n).isNone then
    return some "generated"
  if let .ctorInfo _ := info then return some "generated"
  if let .recInfo _ := info then return some "generated"
  if (← getEnv).isProjectionFn n then return some "generated"
  if ← isInstance n then return some "instance"
  if info.isDefinition && (← isReducible n) then return some "abbreviation"
  return none

/-- Follow `start` through hidden library declarations. Returns the shown library declarations,
the hidden ones passed on the way, and the outside constants. -/
partial def resolve (c : Ctx) (start : NameSet) : MetaM (NameSet × NameMap String × NameSet) := do
  let mut todo := start.toList
  let mut seen : NameSet := {}
  let mut shown : NameSet := {}
  let mut hidden : NameMap String := {}
  let mut out : NameSet := {}
  while true do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      let some info := c.env.find? n | continue
      if !c.inLib n then out := out.insert n; continue
      match ← hiddenWhy? n info with
      | none => shown := shown.insert n
      | some why =>
        hidden := hidden.insert n why
        -- A projection, constructor or recursor belongs to its type.
        let parent := n.getPrefix
        if let some (.inductInfo _) := c.env.find? parent then todo := parent :: todo
        else todo := (constsOf c.env info).toList ++ todo
  return (shown, hidden, out)

/-- "pure Nash equilibrium" from `IsPureNashEquilibrium`, with an article. -/
def readable (n : Name) : String := Id.run do
  let leaf := n.getString!
  let leaf := if leaf.startsWith "Is" && ((leaf.drop 2).toString.front.isUpper) then (leaf.drop 2).toString else leaf
  let mut words : Array String := #[]
  let mut cur := ""
  for c in leaf.toList do
    if c.isUpper && cur != "" then words := words.push cur; cur := ""
    cur := cur.push c
  words := words.push cur
  let keep := ["Nash", "Shapley", "Markov", "Stackelberg", "Bayes"]
  let s := " ".intercalate (words.toList.map fun w => if keep.contains w then w else w.toLower)
  -- Only nouns take an article: "is a saddle point", but "is balanced".
  let nouns := ["game", "potential", "path", "equilibrium", "point", "value", "response", "profile", "plan", "function"]
  unless nouns.contains (words.back!.toLower) do return s
  return (if "aeiouAEIOU".contains s.front then "an " else "a ") ++ s

/-- The fields of a structure with their descriptions. -/
def fieldsOf (env : Environment) (n : Name) : MetaM (Array Json) := do
  unless isStructure env n do return #[]
  let some info := env.find? n | return #[]
  if ← forallTelescope info.type fun _ s => return s.isProp then return #[]
  (getStructureFields env n).mapM fun f => do
    return Json.arr #[toJson (n ++ f).toString, toJson ((← findDocString? env (n ++ f)).getD "")]

/-- The constant at the head of a proposition. -/
def headConst? (e : Expr) : Option Name :=
  e.getAppFn.constName?

/-- Library predicates that imply `target` by a library theorem with no other propositional
hypothesis, directly or through several such theorems. -/
def specialCases (c : Ctx) (target : Name) : MetaM (Array Name) := do
  let mut rules : Array (Name × Name) := #[]
  for (n, info) in c.env.constants.map₁.toList do
    unless info.isTheorem && c.inLib n do continue
    let r ← forallTelescope info.type fun xs b => do
      let some q := headConst? b | return none
      unless c.inLib q do return none
      let mut hyps := #[]
      for x in xs do
        let d ← x.fvarId!.getDecl
        if !d.binderInfo.isInstImplicit && (← isProp d.type) then hyps := hyps.push d.type
      if h : hyps.size = 1 then
        let some p := headConst? hyps[0] | return none
        unless c.inLib p && p != q do return none
        return some (p, q)
      return none
    if let some r := r then rules := rules.push r
  let mut found : Array Name := #[]
  let mut todo := [target]
  while true do
    match todo with
    | [] => break
    | q :: rest =>
      todo := rest
      for (p, q') in rules do
        if q' == q && p != target && !found.contains p then
          found := found.push p
          todo := todo ++ [p]
  return found

def run (st : Style) (root : Name) (targets : List Name) : MetaM Json := do
  let env ← getEnv
  let c : Ctx := { env, root }
  let mut todo := targets
  let mut seen : NameSet := {}
  let mut nodes := #[]
  let mut ext : NameSet := {}
  let mut hiddenAll : NameMap String := {}
  while true do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      let some info := env.find? n | throwError "unknown declaration {n}"
      let (shown, hidden, out) ← resolve c (constsOf env info)
      for (h, w) in hidden.toList do hiddenAll := hiddenAll.insert h w
      let uses := shown.toList.filter (· != n)
      let mut facts := #[]
      for o in out.toList do
        let some oi := env.find? o | continue
        if oi.isTheorem && !(← isInstance o) && !(← isAutoDeclOrPrivate_Internal o) then
          facts := facts.push o
          ext := ext.insert o
      let eq ← try equation st n info catch _ => pure ("", #[])
      nodes := nodes.push <| Json.mkObj [
        ("name", toJson n.toString),
        ("module", toJson (c.modOf n).toString),
        ("theorem", toJson info.isTheorem),
        ("doc", toJson ((← findDocString? env n).getD "")),
        ("equation", toJson eq.1),
        ("classes", .arr (eq.2.map fun (c, t) => Json.arr #[toJson c, toJson t])),
        ("fields", .arr (← fieldsOf env n)),
        ("uses", toJson (uses.map Name.toString)),
        ("facts", toJson (facts.map Name.toString)),
        ("sorry", toJson (out.contains ``sorryAx))]
      todo := uses ++ todo
  let extJson ← ext.toList.mapM fun o => do
    return (o.toString, Json.mkObj [("module", toJson (c.modOf o).toString)])
  -- Hypotheses of the targets that are library predicates, with their special cases.
  let mut special := #[]
  for t in targets do
    let some info := env.find? t | continue
    let heads ← forallTelescope info.type fun xs _ => xs.filterMapM fun x => do
      let ty ← inferType x
      return if ← isProp ty then headConst? ty else none
    for h in heads do
      if c.inLib h then
        special := special.push (h.toString, toJson ((← specialCases c h).map Name.toString))
  -- Abbreviations have no box, so their meaning is listed separately.
  let mut notation_ := #[]
  for (h, w) in hiddenAll.toList do
    if w == "abbreviation" then
      let some info := env.find? h | continue
      notation_ := notation_.push <| Json.mkObj [("name", toJson h.toString),
        ("doc", toJson ((← findDocString? env h).getD "")), ("equation", toJson (← equation st h info).1)]
  -- The symbols to show for the fields and abbreviations listed above.
  let listed := nodes.flatMap (fun n => match n.getObjVal? "fields" with
    | .ok (.arr fs) => fs.filterMap fun f => (f.getArrVal? 0 >>= Json.getStr?).toOption
    | _ => #[]) ++ notation_.filterMap fun n => (n.getObjValAs? String "name").toOption
  let symbols := listed.toList.filterMap fun n =>
    ((st.table.getObjVal? n >>= (·.getObjVal? "show")).toOption).map (n, ·)
  return Json.mkObj [("symbols", Json.mkObj symbols), ("notation", .arr notation_), ("specialCases", Json.mkObj special.toList), ("targets", toJson (targets.map Name.toString)), ("nodes", .arr nodes),
    ("external", Json.mkObj extJson)]

/-- Where to look for the symbols: next to the script, in the library, or in a project that uses it. -/
def notationFiles : List System.FilePath :=
  ["notation.json", "scripts/proof-figures/notation.json", ".lake/packages/GameTheoryLib/scripts/proof-figures/notation.json"]

unsafe def main (args : List String) : IO UInt32 := do
  let (args, file?) ← match args.span (· != "--notation") with
    | (a, [_, f]) => pure (a, some (System.FilePath.mk f))
    | (a, _ :: f :: b) => pure (a ++ b, some (System.FilePath.mk f))
    | (a, _) => pure (a, ← notationFiles.findM? (·.pathExists))
  let mod :: targets := args | usage
  if targets.isEmpty then return ← usage
  let table ← match file? with
    | some f => IO.ofExcept (Json.parse (← IO.FS.readFile f))
    | none => pure (Json.mkObj [])
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := mod.toName }] {} (loadExts := true)
  let root := mod.toName.getRoot
  let ((j, _), _) ← (run { table, root, predicate := readable } root (targets.map (·.toName))).run.toIO
    { fileName := "", fileMap := default } { env }
  IO.println j.compress
  return 0
where
  usage : IO UInt32 := do
    IO.eprintln "Usage: lake env lean --run ProofGraph.lean <module> <theorem> [<theorem>...] [--notation <file>]"
    return 1
