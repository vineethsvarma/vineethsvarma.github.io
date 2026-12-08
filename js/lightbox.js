/* Click-to-enlarge photo viewer for links marked data-lightbox (needs a #lightbox dialog). */
(function () {
  var links = [].slice.call(document.querySelectorAll("[data-lightbox]"));
  var dlg = document.getElementById("lightbox"), img = dlg.querySelector("img"), cap = dlg.querySelector("figcaption"), cur = 0;
  function show(i) {
    cur = (i + links.length) % links.length;
    img.src = links[cur].href;
    var fc = links[cur].parentNode.querySelector("figcaption");
    cap.innerHTML = fc ? fc.innerHTML : "";
  }
  links.forEach(function (a, i) { a.addEventListener("click", function (e) { e.preventDefault(); show(i); dlg.showModal(); }); });
  dlg.querySelector(".lb-close").onclick = function () { dlg.close(); };
  dlg.querySelector(".lb-prev").onclick = function () { show(cur - 1); };
  dlg.querySelector(".lb-next").onclick = function () { show(cur + 1); };
  dlg.addEventListener("click", function (e) { if (e.target === dlg) dlg.close(); });
  document.addEventListener("keydown", function (e) {
    if (!dlg.open) return;
    if (e.key === "ArrowLeft") show(cur - 1);
    if (e.key === "ArrowRight") show(cur + 1);
  });
})();
