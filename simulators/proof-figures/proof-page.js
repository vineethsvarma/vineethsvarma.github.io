// The controls of the proof figures page. proof-figure.js draws the figure.
{
  const $ = id => document.getElementById(id)
  const [pick, view, input, message] = ['proof-pick', 'proof-figure', 'proof-input', 'proof-message'].map($)
  const shows = [...$('proof-show').children]
  const canvas = document.createElement('canvas').getContext('2d')
  const graphviz = Viz.instance()
  let show = 'both'
  let own = null
  let current = 0 // Only the latest request may draw.

  function measure(text, font) {
    canvas.font = font
    return canvas.measureText(text).width
  }
  const example = () => proofExamples.find(e => e.name === pick.value)
  const proof = () => example()?.proof ?? own

  async function draw() {
    const mine = ++current
    const data = proof()
    $('your-proof').hidden = Boolean(example())
    $('proof-own').hidden = !example()
    for (const id of ['proof-svg', 'proof-png']) $(id).disabled = true
    message.textContent = data ? 'Drawing…' : ''
    view.replaceChildren()
    if (!data) return
    try {
      const engine = await graphviz
      // Let the browser show the message first.
      await new Promise(resolve => setTimeout(resolve))
      if (mine !== current) return
      view.innerHTML = drawProof(data, { show, measure, layout: dot => engine.renderJSON(dot), href: n => example() ? n.url : null })
      view.setAttribute('aria-label', 'Proof figure: ' + (example()?.title ?? data.targets.join(', ')))
      // Shrink to the page, but never so far that the text is too small to read. Start at the theorem.
      const svg = view.querySelector('svg')
      svg.style.minWidth = svg.getAttribute('width') * .78 + 'px'
      const theorem = svg.querySelector('rect[fill="#8f185d"]').getBoundingClientRect()
      view.scrollTo(theorem.left + theorem.width / 2 - view.getBoundingClientRect().left - view.clientWidth / 2, 0)
      message.textContent = ''
      for (const id of ['proof-svg', 'proof-png']) $(id).disabled = false
    } catch (error) {
      console.error(error)
      if (mine === current) message.textContent = 'The figure could not be drawn: ' + error.message
    }
  }

  function read(text) {
    own = null
    try {
      own = readProof(text)
    } catch (error) {
      draw()
      message.textContent = error.message
      return
    }
    draw()
  }

  pick.addEventListener('change', () => {
    history.replaceState(null, '', '#' + pick.value)
    draw()
  })
  $('proof-own').addEventListener('click', () => {
    pick.value = 'your-proof'
    pick.dispatchEvent(new Event('change'))
    input.focus({ preventScroll: true })
  })
  for (const button of shows) {
    button.addEventListener('click', () => {
      show = button.value
      for (const other of shows) other.setAttribute('aria-pressed', other === button)
      draw()
    })
  }
  $('proof-draw').addEventListener('click', () => read(input.value))
  input.addEventListener('paste', () => setTimeout(() => read(input.value)))
  $('proof-file').addEventListener('change', async event => {
    const [file] = event.target.files
    event.target.value = '' // So that the same file can be opened again after a change.
    if (!file) return
    const bytes = new Uint8Array(await file.arrayBuffer())
    // Windows PowerShell writes UTF-16.
    read(input.value = new TextDecoder(bytes[0] === 0xff && bytes[1] === 0xfe ? 'utf-16le' : 'utf-8').decode(bytes))
  })

  async function save(type) {
    const svg = new XMLSerializer().serializeToString(view.querySelector('svg'))
    let blob = new Blob([svg], { type: 'image/svg+xml' })
    if (type === 'png') {
      const image = new Image()
      image.src = URL.createObjectURL(blob)
      await image.decode()
      // Twice the size for a sharp picture, within the limits of a canvas.
      const scale = Math.min(2, 8000 / Math.max(image.width, image.height))
      const sheet = Object.assign(document.createElement('canvas'), { width: image.width * scale, height: image.height * scale })
      sheet.getContext('2d').drawImage(image, 0, 0, sheet.width, sheet.height)
      URL.revokeObjectURL(image.src)
      blob = await new Promise(resolve => sheet.toBlob(resolve, 'image/png'))
    }
    const name = (example()?.name ?? proof().targets[0].split('.').at(-1)) + '.' + type
    const a = Object.assign(document.createElement('a'), { href: URL.createObjectURL(blob), download: name })
    a.click()
    setTimeout(() => URL.revokeObjectURL(a.href), 1000)
  }
  $('proof-svg').addEventListener('click', () => save('svg'))
  $('proof-png').addEventListener('click', () => save('png'))

  function open() {
    const name = location.hash.slice(1)
    if ([...pick.options].some(o => o.value === name)) pick.value = name
    draw()
  }
  addEventListener('hashchange', open)
  open()
}
