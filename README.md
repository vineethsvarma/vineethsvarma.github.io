# vineethsvarma.github.io

Personal website of Vineeth S. Varma, served by GitHub Pages at https://vineethsvarma.github.io.

Plain HTML/CSS/JS, with no build step: edit a file, commit, and GitHub Pages republishes within a minute.

| Page | File |
|---|---|
| Home (bio, research themes, contact) | `index.html` |
| Publications | `publications.html` + `js/publications.js` |
| Code & simulators | `simulators.html` (code/projects cards on top, then simulators and games); simulators themselves in `simulators/` |
| Team (students & collaborators) | `team.html` |
| Gallery (captions are in the file) | `gallery.html`, photos in `assets/img/gallery/` |
| Beyond research | `personal.html` |
| Styles (shared by all pages) | `css/style.css` |

## Publications

The publications page loads the list **live from the HAL API** (idHal `vs-varma`), so new
deposits on HAL appear automatically. Entries with the same title (e.g. a preprint and its
published version) are merged, keeping the published version.

If HAL cannot be reached, the page falls back to the copy in `data/publications.json`. To refresh that copy:

```bash
curl -s "https://api.archives-ouvertes.fr/search/?q=authIdHal_s:vs-varma&rows=1000&wt=json&sort=producedDate_tdate%20desc&fl=halId_s,docType_s,title_s,authFullName_s,producedDateY_i,producedDate_s,journalTitle_s,conferenceTitle_s,bookTitle_s,fileMain_s,uri_s,doiId_s,arxivId_s,keyword_s,abstract_s,label_bibtex" \
 | python3 -c "import json,sys,datetime;d=json.load(sys.stdin)['response'];json.dump({'fetched':str(datetime.date.today()),'docs':d['docs']},open('data/publications.json','w'),ensure_ascii=False,separators=(',',':'))"
```

## Adding a simulator

1. Put the self-contained HTML file in `simulators/`.
2. Add a screenshot (about 960×600) to `assets/img/`.
3. Copy one of the `<article class="card sim-card">` blocks in `simulators.html` and adapt it.

## Proof figures

`simulators/proof-figures/` draws Lean proofs in the browser. `ProofGraph.lean` and `notation.json` are
downloads for visitors: they turn a proof into the data that the page reads. `proof-examples.js` holds
the data of the five examples from GameTheoryLib. `graphviz.js` ([viz-js](https://github.com/mdaines/viz-js) 3.32.0,
MIT) places the boxes, and `mathjax-tex.js` ([MathJax](https://www.mathjax.org) 3.2.1, Apache 2.0) sets the equations.

## Files that must stay

- `google10eb3d4e827587c8.html`: Google Search Console verification. **Do not delete or edit it**: Google re-checks it periodically, and removing it loses the verification.
- `.nojekyll`: tells GitHub Pages to serve the files as they are.
- `sitemap.xml`, `robots.txt`: help search engines find the pages. Add new pages to `sitemap.xml`.

## Adding a PhD defense photo

Team activity photos work the same way, in `assets/img/team/` and the "Team activities" section (portrait photos get `class="tall"` on their `<figure>`).

Put the photo in `assets/img/defenses/` as `name-year.jpg` plus a smaller `name-year-thumb.jpg` (about 800 px wide),
then copy one `<figure>` in the "PhD defenses" section of `team.html` and change the file names and caption.
Clicking a photo enlarges it (`js/lightbox.js`, shared with the Gallery page).
