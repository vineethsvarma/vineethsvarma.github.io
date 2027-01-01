// Draws the proof of a theorem from the output of scripts/proof-figures/ProofGraph.lean.
// It needs `typesetTex` (mathjax-tex.js) and an instance of Graphviz (graphviz.js).
//
// Boxes are the library's own definitions and theorems. An arrow means "is used by", and it is
// left out when a chain of arrows already connects the two boxes. Numbers link each box to the
// facts from other libraries that it uses directly, listed at the bottom.
//
// The colors are literal so that a saved figure needs no stylesheet. styles.css maps each of them
// to a dark one, so add new colors there too.
{
  const [boxWidth, targetWidth, pad, base, small] = [300, 380, 13, 13.5, 11.5]
  const [mathScale, indent, margin] = [1.13, 16, 28]
  const [ink, muted, edge] = ['#1d1722', '#5b5263', '#8e7c96']
  const styles = { // fill, border, color of the label
    Definition: ['#f0eaf7', '#4d227a', '#4d227a'],
    Step: ['#ffffff', '#9c1963', '#8f185d'],
    Theorem: ['#8f185d', '#8f185d', '#ffffff'],
  }
  // Fonts of the system only: a saved picture cannot load a web font.
  const sans = "system-ui, 'Segoe UI', Helvetica, Arial, sans-serif"
  const mono = "'DejaVu Sans Mono', Menlo, Consolas, monospace"
  // Facts about equality and logic that every proof uses are not worth listing.
  const unlisted = /^(Init|Std|Lean|Batteries|Mathlib\.Tactic)(\.|$)/
  const alwaysListed = new Set(['Classical.axiomOfChoice'])
  const classes = {
    Finite: 'finite', Fintype: 'finite', Nonempty: 'nonempty', Countable: 'countable', LinearOrder: 'linearly ordered',
    PartialOrder: 'partially ordered', Preorder: 'preordered', AddGroup: 'a group', AddCommGroup: 'an abelian group',
    AddRightStrictMono: 'with strictly monotone addition',
  }
  const unsaid = new Set(['DecidableEq']) // holds for every type in classical mathematics
  const greek = Object.fromEntries([...'αβγδεηθκμνπρστφψωΦΨΓΩ'].map((c, i) => [c, ('alpha beta gamma delta varepsilon eta theta ' +
    'kappa mu nu pi rho sigma tau varphi psi omega Phi Psi Gamma Omega').split(' ')[i]]))
  const esc = text => String(text).replaceAll('&', '&amp;').replaceAll('<', '&lt;').replaceAll('>', '&gt;').replaceAll('"', '&quot;')
  const sum = list => list.reduce((a, b) => a + b, 0)
  const last = list => list[list.length - 1]

  /** Cuts a formula at the break marks outside brackets. Marks inside brackets are dropped. */
  function segments(tex, mark = '¦') {
    const out = ['']
    let depth = 0
    for (const c of tex) {
      if (c === mark || (c === '‖' && depth)) {
        if (!depth) out.push('')
        continue
      }
      depth += '([{'.includes(c) - ')]}'.includes(c)
      out[out.length - 1] += c
    }
    return out
  }

  function firstSentence(doc) {
    return doc.split('\n\n')[0].split(/\s+/).filter(Boolean).join(' ').split(/(?<=[.!?])\s+(?=[A-Z`])/)[0].replaceAll('**', '')
  }

  /** "Nash equilibrium" from `IsNashEquilibrium`. */
  function readable(name) {
    const words = last(name.split('.')).replace(/^Is(?=[A-Z])/, '').replace(/(?<=[a-z0-9])(?=[A-Z])/g, ' ').split(' ')
    const names = ['Nash', 'Shapley', 'Markov', 'Stackelberg', 'Bayes']
    const text = words.map(w => names.includes(w) ? w : w.toLowerCase()).join(' ')
    return text[0].toUpperCase() + text.slice(1)
  }

  /** Leaves out each arrow that a longer chain of arrows replaces. */
  function reduceEdges(edges) {
    const next = new Map()
    for (const [a, b] of edges) next.set(a, [...next.get(a) ?? [], b])
    return edges.filter(([a, b]) => {
      const todo = next.get(a).filter(x => x !== b)
      const seen = new Set()
      while (todo.length) {
        const x = todo.pop()
        if (x === b) return false
        if (!seen.has(x)) { seen.add(x); todo.push(...next.get(x) ?? []) }
      }
      return true
    })
  }

  /** Reads what ProofGraph.lean printed, also with warnings of Lean around it. */
  globalThis.readProof = text => {
    const start = text.search(/\{\s*"/)
    if (start < 0) throw new Error(/\b(theorem|lemma|def|example)\b/.test(text)
      ? 'This looks like Lean code. Run the command above and paste what it prints.'
      : 'No proof data found. The output of the command starts with {" and ends with }.')
    let data
    try {
      data = JSON.parse(text.slice(start, text.lastIndexOf('}') + 1))
    } catch {
      throw new Error('The data is incomplete. Copy the whole output, or save it to a file and open that.')
    }
    const strings = list => Array.isArray(list) && list.every(x => typeof x === 'string')
    const pairs = list => Array.isArray(list) && list.every(x => strings(x) && x.length === 2)
    const good = strings(data.targets) && data.targets.length && Array.isArray(data.nodes) && Array.isArray(data.notation) &&
      data.external && data.specialCases && Object.values(data.specialCases).every(strings) &&
      data.nodes.every(n => n && [n.name, n.doc, n.equation].every(x => typeof x === 'string') && strings(n.uses) && strings(n.facts) &&
        pairs(n.classes) && pairs(n.fields)) &&
      data.notation.every(n => n && [n.name, n.doc, n.equation].every(x => typeof x === 'string')) &&
      data.targets.every(t => data.nodes.some(n => n.name === t))
    if (!good) throw new Error('This is not the output of ProofGraph.lean, or it comes from another version of the script.')
    if (data.nodes.length > 200) throw new Error(`This proof uses ${data.nodes.length} results of its project, too many for a readable figure. Pick one of its steps.`)
    return data
  }

  /**
   * The figure as an SVG string.
   * `show` is "both", "text" or "equations"; `measure(text, font)` gives the width of a text at 100px;
   * `layout(dot)` runs Graphviz; `href(node)` gives the page of a declaration, if there is one.
   */
  globalThis.drawProof = (data, { show = 'both', measure, layout, href = () => null }) => {
    const nodes = new Map(data.nodes.map(n => [n.name, n]))
    const targets = new Set(data.targets)
    const symbols = data.symbols ?? {}
    const root = data.targets[0].split('.')[0] + '.'

    const widths = new Map()
    function width(text, size, kind = 'text', bold = false) {
      if (kind === 'tex') return typesetTex(text).w * size * mathScale
      const key = kind + bold + text
      if (!widths.has(key)) widths.set(key, measure(text, `${bold ? 600 : 400} 100px ${kind === 'code' ? mono : sans}`))
      return widths.get(key) * size / 100 * (kind === 'code' ? .92 : 1)
    }
    // A formula that MathJax cannot read is left out, and the box keeps its sentence.
    function readableTex(tex) {
      try {
        for (const part of segments(tex.replaceAll('‖', ''))) typesetTex('{}' + part)
        return true
      } catch { return false }
    }

    /** Splits into [string, kind]: code in backticks, TeX in dollars, single letters in backticks as TeX. */
    function runsOf(text) {
      return text.split(/(`[^`]*`|\$[^$]*\$)/).flatMap(part => {
        if (/^\$.*\$$/s.test(part)) return readableTex(part.slice(1, -1)) ? [[part.slice(1, -1), 'tex']] : [[part, 'text']]
        if (/^`.*`$/s.test(part)) {
          const code = part.slice(1, -1)
          if (!/^[\p{L}\d]( [+-] \d+)?$/u.test(code)) return [[code, 'code']]
          return [[[...code].map(c => greek[c] ? `{\\${greek[c]}}` : c).join(''), 'tex']]
        }
        return part.split(/( )/).filter(Boolean).map(w => [w, 'text'])
      })
    }
    /** Breaks a text into lines of runs. Runs with no space between them stay together. */
    function wrap(text, size, room, bold = false, kind = 'text') {
      const words = kind === 'text' ? runsOf(text) : [[text, kind]]
      const lines = [[]]
      let x = 0
      for (let k = 0; k < words.length;) {
        if (words[k][0] === ' ') { k++; continue }
        const space = k > 0 && words[k - 1][0] === ' '
        const unit = []
        while (k < words.length && words[k][0] !== ' ') unit.push(words[k++])
        const w = sum(unit.map(([t, what]) => width(t, size, what, bold)))
        let gap = last(lines).length && space ? width(' ', size) : 0
        if (last(lines).length && x + gap + w > room) { lines.push([]); x = gap = 0 }
        last(lines).push(...gap ? [[' ', 'text']] : [], ...unit)
        x += gap + w
      }
      return lines.filter(line => line.length)
    }
    /** Fills lines with the segments of a formula. Lines after the first are indented. */
    function equationLines(tex, size, room) {
      const todo = segments(tex).flatMap(strong => {
        const plain = strong.replaceAll('‖', '')
        return width(plain, size, 'tex') <= 1.2 * room - indent ? [plain] : segments(strong, '‖')
      })
      const limit = Math.max(room, ...todo.map(part => indent + width(part, size, 'tex')))
      const lines = []
      let line = ''
      for (let part of todo) {
        // The empty group keeps the space around a relation at the start of a line.
        if (/^(\\(iff|implies|le|ge|ne|in)\b|[=<>:])/.test(part)) part = '{}' + part
        if (line && width(line + part, size, 'tex') > limit - (lines.length ? indent : 0)) { lines.push(line); line = '' }
        line += line ? part : part.replace(/^\\;/, '')
      }
      return [...lines, line]
    }

    /** Measures a box. */
    function box(kind, rows, w) {
      const room = w - 2 * pad
      const lines = [{ x: 0, y: pad + small, size: small, bold: true, color: styles[kind][2], runs: [[kind, 'text']] }]
      let y = pad + small
      for (const { text, size, bold = false, what = 'text', color, gap } of rows) {
        y += gap
        if (what === 'tex') {
          equationLines(text, size, room).forEach((tex, k) => {
            const [em, x, shape] = [size * mathScale, k ? indent : 0, typesetTex(tex)]
            y += Math.max(shape.h * em, size * .8) + size * .48
            w = Math.max(w, shape.w * em + x + 2 * pad)
            lines.push({ x, y, size, color, runs: [[tex, 'tex']] })
            y += Math.max(shape.d * em - size * .18, 0)
          })
        } else {
          for (const runs of wrap(text, size, room, bold, what)) {
            y += size * 1.34
            w = Math.max(w, sum(runs.map(([t, k]) => width(t, size, k, bold))) + 2 * pad)
            lines.push({ x: 0, y, size, bold, color, runs })
          }
        }
      }
      return { kind, w, h: y + pad - 2, lines }
    }

    function content(n) {
      const kind = targets.has(n.name) ? 'Theorem' : n.theorem ? 'Step' : 'Definition'
      const main = kind === 'Theorem' ? '#ffffff' : ink
      const side = kind === 'Theorem' ? '#f7e3ee' : muted
      const w = kind === 'Theorem' ? targetWidth : boxWidth
      const rows = []
      if (kind === 'Definition') rows.push({ text: readable(n.name), size: base + 1.5, bold: true, color: main, gap: 1 })
      let equation = show !== 'text' && n.equation.length < 700 && readableTex(n.equation) ? n.equation : ''
      const sides = equation.replaceAll('‖', '').split('¦:= ')
      if (sides.length === 2 && sides[0] === sides[1]) equation = '' // The symbol already says it.
      // Without an equation, a box that its fields do not explain keeps its sentence.
      if ((show !== 'equations' && n.doc) || !(equation || n.fields.length)) {
        rows.push({ text: firstSentence(n.doc) || readable(n.name).replaceAll('_', ' '), size: kind === 'Theorem' ? base : small + 1,
          bold: kind === 'Theorem', color: kind === 'Theorem' ? main : side, gap: 2 })
      }
      if (equation) rows.push({ text: equation, size: base, what: 'tex', color: main, gap: 5 })
      const described = n.fields.filter(([f, doc]) => doc || symbols[f])
      const fields = show === 'text' ? [] : described
      // Without any description, at least name the fields.
      if (!described.length && !n.doc && n.fields.length) rows.push({ text: n.fields.map(([f]) => `\`${last(f.split('.'))}\``).join(', '), size: base, color: main, gap: 5 })
      fields.forEach(([f, doc], k) => {
        const symbol = symbols[f] ? `$${symbols[f]}$` : `\`${last(f.split('.'))}\``
        rows.push({ text: `${symbol}: ${firstSentence(doc)}`.trimEnd(), size: base, color: main, gap: k ? 2 : 5 })
      })
      const cases = data.specialCases[n.name] ?? []
      if (cases.length) rows.push({ text: `Special cases: ${cases.map(c => readable(c).toLowerCase()).join(', ')}.`, size: small, color: side, gap: 6 })
      if (kind === 'Theorem') {
        const by = new Map()
        for (const [cls, arg] of n.classes) {
          const name = last(cls.split('.'))
          if (!unsaid.has(name)) by.set(arg, [...by.get(arg) ?? [], classes[name] ?? `\`${name}\``])
        }
        const said = [...by].map(([arg, list]) => `$${arg}$ ` + (list.length > 1 ? list.slice(0, -1).join(', ') + ' and ' : '') + last(list))
        if (said.length) rows.push({ text: `Assumes ${said.join(', ')}.`, size: small + .5, color: side, gap: 6 })
      }
      if (n.sorry) rows.push({ text: 'Not proved yet: uses sorry.', size: small + .5, bold: true, color: kind === 'Theorem' ? main : '#a53418', gap: 6 })
      const parts = (n.name.startsWith(root) ? n.name.slice(root.length) : n.name).split('.')
      while (parts.length > 1 && (kind === 'Definition' || width(parts.join('.'), small - .5, 'code') > w - 2 * pad)) parts.shift()
      rows.push({ text: parts.join('.'), size: small - .5, what: 'code', color: side, gap: 6 })
      const facts = n.facts.filter(f => alwaysListed.has(f) || !unlisted.test(data.external[f]?.module ?? '')).sort()
      if (facts.length > 7) facts.splice(6, Infinity, `and ${facts.length - 6} more`)
      return { ...box(kind, rows, w), name: n.name, url: href(n), facts }
    }

    const boxes = data.nodes.map(content)
    const ids = new Map(boxes.map((b, k) => [b.name, k]))
    const edges = reduceEdges(data.nodes.flatMap(n => n.uses.filter(u => nodes.has(u)).map(u => [u, n.name])))

    // Let Graphviz place the boxes. Its y axis points up.
    const graph = layout(['digraph{rankdir=BT;nodesep=.42;ranksep=.6;splines=true;node[shape=box,fixedsize=true];edge[arrowhead=none];',
      ...boxes.map((b, k) => `n${k}[width=${(b.w / 72).toFixed(4)},height=${(b.h / 72).toFixed(4)}];`),
      ...edges.map(([a, b]) => `n${ids.get(a)}->n${ids.get(b)};`), '}'].join('\n'))
    const [, , gw, gh] = graph.bb.split(',').map(Number)
    for (const o of graph.objects) {
      const [x, y] = o.pos.split(',').map(Number)
      Object.assign(boxes[Number(o.name.slice(1))], { x, y: gh - y })
    }
    const curves = (graph.edges ?? []).map(e => e.pos.replace(/[es],\S+ /g, '').split(' ').map(p => p.split(',').map(Number)).map(([x, y]) => [x, gh - y]))

    function drawRuns(x, y, { size, bold = false, color, runs }) {
      // Join neighboring words into one piece of text.
      const joined = []
      for (const [t, kind] of runs) {
        if (kind === 'text' && last(joined)?.[1] === 'text') last(joined)[0] += t
        else joined.push([t, kind])
      }
      let out = ''
      for (const [t, kind] of joined) {
        if (kind === 'tex') {
          out += `<g transform="translate(${x.toFixed(2)} ${y.toFixed(2)}) scale(${(size * mathScale / 1000).toFixed(5)})" color="${color}">${typesetTex(t).svg}</g>`
        } else if (t.trim()) {
          out += `<text x="${x.toFixed(2)}" y="${y.toFixed(2)}" font-size="${(size * (kind === 'code' ? .92 : 1)).toFixed(2)}" fill="${color}" xml:space="preserve"${
            kind === 'code' ? ` font-family="${mono}"` : ''}${bold ? ' font-weight="600"' : ''} textLength="${width(t, size, kind, bold).toFixed(1)}">${esc(t)}</text>`
        }
        x += width(t, size, kind, bold)
      }
      return out
    }
    const badge = (k, x, y) => `<circle cx="${x.toFixed(1)}" cy="${y.toFixed(1)}" r="8.5" fill="${muted}"/>` +
      `<text x="${x.toFixed(1)}" y="${(y + 4).toFixed(1)}" font-size="${small}" font-weight="600" fill="#ffffff" text-anchor="middle">${k}</text>`

    // Abbreviations have no box, so their meaning is listed below the figure.
    let y = gh
    const notes = []
    // Without equations, explain only the symbols that the assumptions mention.
    const mentioned = new Set(data.targets.flatMap(t => nodes.get(t).classes.map(c => c[1])))
    const explained = data.notation.filter(n => n.doc && readableTex(segments(n.equation)[0]) && (show !== 'text' || mentioned.has(segments(n.equation)[0])))
    if (explained.length) {
      y += 30
      notes.push(drawRuns(0, y, { size: base, bold: true, color: ink, runs: [['Notation', 'text']] }))
      for (const n of explained) {
        const symbol = symbols[n.name] ?? segments(n.equation)[0].replace(/:$/, '')
        for (const runs of wrap(symbol ? `$${symbol}$: ${firstSentence(n.doc)}` : `\`${last(n.name.split('.'))}\`: ${firstSentence(n.doc)}`, base, gw)) {
          y += 20
          notes.push(drawRuns(0, y, { size: base, color: ink, runs }))
        }
      }
    }

    // One column of facts for each box that uses some, numbered from the bottom of the figure.
    const users = boxes.filter(b => b.facts.length).sort((a, b) => b.y - a.y || a.x - b.x)
    const top = y + 20
    const cells = []
    let full = gw
    if (users.length) {
      let [x, row, tall] = [0, y + 58, 0]
      users.forEach((b, k) => {
        b.mark = k + 1
        const w = Math.max(...b.facts.map(f => width(f, small / .92, 'code'))) + 46
        if (x && x + w - 23 > gw) { row += tall + 12; x = tall = 0 }
        cells.push(badge(b.mark, x + 8.5, row + 8), ...b.facts.map((f, n) => `<text x="${(x + 23).toFixed(1)}" y="${(row + 12 + 16 * n).toFixed(1)}" font-size="${
          small}" fill="${ink}" font-family="${mono}">${esc(f)}</text>`))
        x += w
        full = Math.max(full, x - 23)
        tall = Math.max(tall, b.facts.length * 16)
      })
      y = row + tall + 4
    }
    const captions = ['An arrow means “is used by”. An arrow is left out when a chain of arrows already connects the two boxes.',
      ...users.length ? ['A number on a box points to the facts that it uses directly. Steps leave out assumptions on the types, such as finiteness.'] : []]
      .flatMap(text => wrap(text, small, full))
    const others = Object.values(data.external).every(f => /^(Mathlib|Init|Std|Lean|Batteries)(\.|$)/.test(f?.module ?? '')) ? 'Mathlib and Lean' : 'Mathlib, Lean and other libraries'
    const [w, h] = [full + 2 * margin, y + 14 + captions.length * 17 + 2 * margin].map(Math.ceil)

    return [`<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${w} ${h}" width="${w}" height="${h}" font-family="${sans}">`,
      `<defs><marker id="proof-arrow" viewBox="0 0 8 8" refX="7" refY="4" markerWidth="8" markerHeight="8" markerUnits="userSpaceOnUse" orient="auto"><path d="M0 .6 7.4 4 0 7.4z" fill="${edge}"/></marker></defs>`,
      `<rect class="backdrop" width="100%" height="100%" fill="#ffffff"/><g transform="translate(${margin} ${margin})">`,
      ...users.length ? [`<rect x="-14" y="${top.toFixed(1)}" width="${(full + 28).toFixed(1)}" height="${(y - top).toFixed(1)}" rx="8" fill="#eceaef"/>`,
        `<text x="0" y="${(top + 22).toFixed(1)}" font-size="${base}" font-weight="600" fill="${ink}">Foundation: facts from ${others}</text>`, ...cells] : [],
      ...notes,
      ...curves.map(([start, ...rest]) => `<path d="M${start.map(v => v.toFixed(1)).join(' ')}C${rest.flat().map(v => v.toFixed(1)).join(' ')}" fill="none" stroke="${edge}" stroke-width="1.5" marker-end="url(#proof-arrow)"/>`),
      ...boxes.map(b => {
        const [x, y] = [b.x - b.w / 2, b.y - b.h / 2]
        const [fill, border] = styles[b.kind]
        const inside = `<title>${esc(b.name)}</title><rect x="${x.toFixed(1)}" y="${y.toFixed(1)}" width="${b.w.toFixed(1)}" height="${b.h.toFixed(1)}" rx="${
          b.kind === 'Definition' ? 12 : 4}" fill="${fill}" stroke="${border}" stroke-width="1.5"/>` +
          b.lines.map(line => drawRuns(x + pad + line.x, y + line.y, line)).join('') + (b.mark ? badge(b.mark, x + b.w - 17, y + 17) : '')
        return b.url ? `<a href="${esc(b.url)}" target="_blank" rel="noopener">${inside}</a>` : `<g>${inside}</g>`
      }),
      ...captions.map((runs, k) => drawRuns(0, y + 30 + 17 * k, { size: small, color: muted, runs })),
      '</g></svg>'].join('\n')
  }
}
