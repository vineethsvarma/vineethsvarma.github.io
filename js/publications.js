/* Publications page: loads the HAL record for idHal "vs-varma" (live, with a
   bundled snapshot as fallback), then filters, sorts and groups it. */
(function () {
  "use strict";

  const ID_HAL = "vs-varma";
  const FIELDS = [
    "halId_s", "docType_s", "title_s", "authFullName_s", "producedDateY_i", "producedDate_s",
    "journalTitle_s", "conferenceTitle_s", "bookTitle_s", "fileMain_s", "uri_s", "doiId_s",
    "arxivId_s", "keyword_s", "abstract_s", "label_bibtex"
  ].join(",");
  const API = "https://api.archives-ouvertes.fr/search/?q=authIdHal_s:" + ID_HAL +
    "&rows=1000&wt=json&sort=producedDate_tdate%20desc&fl=" + FIELDS;
  const SNAPSHOT = "data/publications.json";

  // HAL document types → display groups. HDR and PhD thesis are merged.
  const TYPES = {
    ART:       { label: "Journal articles",    short: "Journal",   order: 1 },
    COMM:      { label: "Conference papers",   short: "Conference", order: 2 },
    COUV:      { label: "Book chapters",       short: "Chapter",   order: 3 },
    UNDEFINED: { label: "Preprints",           short: "Preprint",  order: 4 },
    PATENT:    { label: "Patents",             short: "Patent",    order: 5 },
    THESIS:    { label: "Theses & HDR",        short: "Thesis",    order: 6 },
    POSTER:    { label: "Posters",             short: "Poster",    order: 7 },
    OTHER:     { label: "Other",               short: "Other",     order: 8 }
  };
  const typeOf = (t) => (t === "HDR" || t === "THESE") ? "THESIS" : (TYPES[t] ? t : "OTHER");
  // Used to keep the most "final" version when HAL holds duplicates of one work.
  const RANK = { ART: 1, COUV: 2, COMM: 3, THESIS: 4, PATENT: 5, POSTER: 6, UNDEFINED: 7, OTHER: 8 };

  const ME = /^v(ineeth)?\.?\s.*varma$/i;
  const NOISE_KW = /^(FOS\s|\[)|\b(cs|eess|math|physics|stat|econ|q-bio)[A-Z]{2}$/;

  const $ = (s) => document.querySelector(s);
  const els = {
    q: $("#q"), sort: $("#sort"), group: $("#group"), from: $("#from"), to: $("#to"),
    pdf: $("#pdf"), chips: $("#type-chips"), list: $("#list"), info: $("#info"),
    source: $("#source"), reset: $("#reset"), active: $("#active")
  };

  const state = { q: "", types: new Set(), sort: "new", group: "year", from: "", to: "", pdf: false, kw: "" };
  let pubs = [];

  /* ---------- data ---------- */

  const norm = (s) => (s || "").toLowerCase().normalize("NFD").replace(/[̀-ͯ]/g, "").replace(/[^a-z0-9]+/g, " ").trim();
  const first = (v) => Array.isArray(v) ? v[0] : v;

  function prepare(docs) {
    const byTitle = new Map();
    for (const d of docs) {
      const p = {
        id: d.halId_s,
        type: typeOf(d.docType_s),
        rawType: d.docType_s,
        title: first(d.title_s) || "(untitled)",
        authors: d.authFullName_s || [],
        year: d.producedDateY_i || 0,
        date: d.producedDate_s || String(d.producedDateY_i || ""),
        venue: d.journalTitle_s || d.conferenceTitle_s || d.bookTitle_s || "",
        pdf: d.fileMain_s || "",
        hal: d.uri_s || ("https://hal.science/" + d.halId_s),
        doi: d.doiId_s || "",
        arxiv: d.arxivId_s || "",
        keywords: (d.keyword_s || []).filter((k) => !NOISE_KW.test(k)),
        abstract: first(d.abstract_s) || "",
        bibtex: d.label_bibtex || ""
      };
      if (!p.venue && p.arxiv) p.venue = "arXiv:" + p.arxiv;
      if (!p.venue && p.rawType === "HDR") p.venue = "Habilitation à diriger des recherches";
      if (!p.venue && p.rawType === "THESE") p.venue = "PhD thesis";

      const key = norm(p.title);
      const prev = byTitle.get(key);
      if (!prev) { byTitle.set(key, p); continue; }
      // Merge duplicates: keep the most final version, borrow missing links.
      const [keep, drop] = (RANK[p.type] < RANK[prev.type] ||
        (RANK[p.type] === RANK[prev.type] && !prev.pdf && p.pdf)) ? [p, prev] : [prev, p];
      for (const f of ["pdf", "doi", "arxiv", "abstract", "bibtex"]) if (!keep[f] && drop[f]) keep[f] = drop[f];
      if (!keep.keywords.length) keep.keywords = drop.keywords;
      byTitle.set(key, keep);
    }
    return [...byTitle.values()].map((p) => ({
      ...p,
      haystack: norm([p.title, p.authors.join(" "), p.venue, p.keywords.join(" "), p.year].join(" "))
    }));
  }

  async function load() {
    try {
      const ctrl = new AbortController();
      const timer = setTimeout(() => ctrl.abort(), 7000);
      const r = await fetch(API, { signal: ctrl.signal });
      clearTimeout(timer);
      if (!r.ok) throw new Error(r.status);
      const j = await r.json();
      els.source.textContent = "Synced live from HAL.";
      return j.response.docs;
    } catch (e) {
      const r = await fetch(SNAPSHOT);
      const j = await r.json();
      els.source.textContent = "HAL could not be reached; showing the copy saved on " + j.fetched + ".";
      return j.docs;
    }
  }

  /* ---------- url state ---------- */

  function readUrl() {
    const u = new URLSearchParams(location.search);
    state.q = u.get("q") || "";
    state.types = new Set((u.get("type") || "").split(",").filter((t) => TYPES[t]));
    state.sort = u.get("sort") || "new";
    state.group = u.get("group") || "year";
    state.from = u.get("from") || "";
    state.to = u.get("to") || "";
    state.pdf = u.get("pdf") === "1";
    state.kw = u.get("kw") || "";
  }
  function writeUrl() {
    const u = new URLSearchParams();
    if (state.q) u.set("q", state.q);
    if (state.types.size) u.set("type", [...state.types].join(","));
    if (state.sort !== "new") u.set("sort", state.sort);
    if (state.group !== "year") u.set("group", state.group);
    if (state.from) u.set("from", state.from);
    if (state.to) u.set("to", state.to);
    if (state.pdf) u.set("pdf", "1");
    if (state.kw) u.set("kw", state.kw);
    const s = u.toString();
    history.replaceState(null, "", s ? "?" + s : location.pathname);
  }

  /* ---------- rendering ---------- */

  const esc = (s) => String(s).replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));

  function highlight(text, terms) {
    let html = esc(text);
    if (!terms.length) return html;
    for (const t of terms) {
      if (t.length < 2) continue;
      const re = new RegExp("(" + t.replace(/[.*+?^${}()|[\]\\]/g, "\\$&") + ")", "gi");
      html = html.replace(/(^|>)([^<]+)/g, (m, a, b) => a + b.replace(re, "<mark>$1</mark>"));
    }
    return html;
  }

  function filtered() {
    const terms = norm(state.q).split(" ").filter(Boolean);
    const kw = state.kw.toLowerCase();
    return pubs.filter((p) =>
      (!state.types.size || state.types.has(p.type)) &&
      (!state.from || p.year >= +state.from) &&
      (!state.to || p.year <= +state.to) &&
      (!state.pdf || p.pdf) &&
      (!kw || p.keywords.some((k) => k.toLowerCase() === kw)) &&
      terms.every((t) => p.haystack.includes(t))
    );
  }

  function sorted(list) {
    const byDate = (a, b) => (b.date || "").localeCompare(a.date || "") || a.title.localeCompare(b.title);
    const fns = {
      new: byDate,
      old: (a, b) => -byDate(a, b),
      title: (a, b) => a.title.localeCompare(b.title),
      type: (a, b) => TYPES[a.type].order - TYPES[b.type].order || byDate(a, b)
    };
    return list.slice().sort(fns[state.sort] || byDate);
  }

  function renderPub(p, terms) {
    const authors = p.authors.map((a) => ME.test(a) ? '<span class="me">' + highlight(a, terms) + "</span>" : highlight(a, terms)).join(", ");
    const titleHref = p.pdf || p.hal;
    const links = [];
    if (p.pdf) links.push('<a href="' + esc(p.pdf) + '" target="_blank" rel="noopener">PDF</a>');
    links.push('<a href="' + esc(p.hal) + '" target="_blank" rel="noopener">HAL</a>');
    if (p.doi && !p.doi.startsWith("10.48550")) links.push('<a href="https://doi.org/' + esc(p.doi) + '" target="_blank" rel="noopener">DOI</a>');
    if (p.arxiv) links.push('<a href="https://arxiv.org/abs/' + esc(p.arxiv) + '" target="_blank" rel="noopener">arXiv</a>');
    if (p.abstract) links.push('<button class="linkbtn" data-toggle="abs">Abstract</button>');
    if (p.bibtex) links.push('<button class="linkbtn" data-toggle="bib">BibTeX</button>');

    const kws = p.keywords.slice(0, 6).map((k) => '<button data-kw="' + esc(k) + '">' + esc(k) + "</button>").join("");
    return '<li class="pub" data-id="' + esc(p.id) + '">' +
      '<div class="title"><span class="badge ' + p.type + '">' + TYPES[p.type].short + "</span>" +
      '<a href="' + esc(titleHref) + '" target="_blank" rel="noopener">' + highlight(p.title, terms) + "</a></div>" +
      '<div class="authors">' + authors + "</div>" +
      '<div class="venue">' + (p.venue ? "<i>" + highlight(p.venue, terms) + "</i>, " : "") + (p.year || "") + "</div>" +
      '<div class="actions">' + links.join("") + "</div>" +
      (kws ? '<div class="kw">' + kws + "</div>" : "") +
      "</li>";
  }

  function render() {
    writeUrl();
    const terms = norm(state.q).split(" ").filter(Boolean);
    const list = sorted(filtered());

    // type chip counts reflect every other active filter
    const saved = state.types; state.types = new Set();
    const base = filtered(); state.types = saved;
    const counts = {};
    for (const p of base) counts[p.type] = (counts[p.type] || 0) + 1;
    els.chips.innerHTML = Object.keys(TYPES)
      .filter((t) => pubs.some((p) => p.type === t))
      .sort((a, b) => TYPES[a].order - TYPES[b].order)
      .map((t) => '<button class="chip" data-type="' + t + '" aria-pressed="' + state.types.has(t) + '">' +
        TYPES[t].label + '<span class="n">' + (counts[t] || 0) + "</span></button>").join("");

    els.active.innerHTML = state.kw ? 'Keyword: <b>' + esc(state.kw) + '</b> <button class="linkbtn" data-clear-kw>remove</button>' : "";
    els.info.textContent = list.length + " of " + pubs.length + " publications";
    els.reset.hidden = !(state.q || state.types.size || state.from || state.to || state.pdf || state.kw);

    if (!list.length) { els.list.innerHTML = '<p class="empty">No publication matches these filters.</p>'; return; }

    let groups;
    if (state.group === "none") groups = [["", list]];
    else {
      const m = new Map();
      const keyOf = state.group === "type" ? (p) => p.type : (p) => p.year || "Undated";
      const ordered = state.group === "type"
        ? list.slice().sort((a, b) => TYPES[a.type].order - TYPES[b.type].order)
        : list;
      for (const p of ordered) { const k = keyOf(p); if (!m.has(k)) m.set(k, []); m.get(k).push(p); }
      groups = [...m.entries()];
      if (state.group === "year") groups.sort((a, b) => state.sort === "old" ? a[0] - b[0] : b[0] - a[0]);
    }

    els.list.innerHTML = groups.map(([k, ps]) =>
      (k !== "" ? '<h2 class="group-title" id="g-' + esc(k) + '">' + esc(state.group === "type" ? TYPES[k].label : k) +
        '<span class="count">' + ps.length + "</span></h2>" : "") +
      '<ol class="pubs">' + ps.map((p) => renderPub(p, terms)).join("") + "</ol>"
    ).join("");
  }

  function fillYears() {
    const years = [...new Set(pubs.map((p) => p.year).filter(Boolean))].sort((a, b) => b - a);
    const opts = years.map((y) => '<option value="' + y + '">' + y + "</option>").join("");
    els.from.innerHTML = '<option value="">Any</option>' + opts;
    els.to.innerHTML = '<option value="">Any</option>' + opts;
  }

  function syncControls() {
    els.q.value = state.q; els.sort.value = state.sort; els.group.value = state.group;
    els.from.value = state.from; els.to.value = state.to; els.pdf.checked = state.pdf;
  }

  /* ---------- events ---------- */

  let t;
  els.q.addEventListener("input", () => { clearTimeout(t); t = setTimeout(() => { state.q = els.q.value; render(); }, 120); });
  els.sort.addEventListener("change", () => { state.sort = els.sort.value; render(); });
  els.group.addEventListener("change", () => { state.group = els.group.value; render(); });
  els.from.addEventListener("change", () => { state.from = els.from.value; render(); });
  els.to.addEventListener("change", () => { state.to = els.to.value; render(); });
  els.pdf.addEventListener("change", () => { state.pdf = els.pdf.checked; render(); });
  els.reset.addEventListener("click", () => {
    Object.assign(state, { q: "", types: new Set(), from: "", to: "", pdf: false, kw: "" });
    syncControls(); render();
  });
  els.chips.addEventListener("click", (e) => {
    const b = e.target.closest("[data-type]"); if (!b) return;
    const ty = b.dataset.type;
    state.types.has(ty) ? state.types.delete(ty) : state.types.add(ty);
    render();
  });
  els.active.addEventListener("click", (e) => { if (e.target.closest("[data-clear-kw]")) { state.kw = ""; render(); } });
  els.list.addEventListener("click", (e) => {
    const kw = e.target.closest("[data-kw]");
    if (kw) { state.kw = kw.dataset.kw; render(); window.scrollTo({ top: 0, behavior: "smooth" }); return; }
    const tg = e.target.closest("[data-toggle]"); if (!tg) return;
    const li = tg.closest(".pub");
    const p = pubs.find((x) => x.id === li.dataset.id);
    const cls = tg.dataset.toggle === "abs" ? "abstract" : "bib";
    const open = li.querySelector("." + cls);
    if (open) { open.remove(); return; }
    let node;
    if (cls === "abstract") { node = document.createElement("div"); node.className = "abstract"; node.textContent = p.abstract; }
    else {
      node = document.createElement("div"); node.className = "bib";
      const pre = document.createElement("pre"); pre.className = "bib"; pre.textContent = p.bibtex;
      const copy = document.createElement("button"); copy.className = "linkbtn"; copy.textContent = "Copy to clipboard";
      copy.style.fontSize = ".82rem";
      copy.onclick = () => navigator.clipboard.writeText(p.bibtex).then(() => { copy.textContent = "Copied ✓"; });
      node.append(pre, copy);
    }
    li.appendChild(node);
  });

  /* ---------- go ---------- */

  readUrl();
  load().then((docs) => {
    pubs = prepare(docs);
    fillYears();
    syncControls();
    render();
  }).catch(() => {
    els.list.innerHTML = '<p class="empty">The publication list could not be loaded. See all publications on <a href="https://hal.science/search/index/q/*/authIdHal_s/' + ID_HAL + '">HAL</a>.</p>';
  });
})();
