function required<T>(value: T | null, name: string): T {
  if (value === null) throw Error("Missing " + name);
  return value;
}

function element(id: string) {
  return required(document.getElementById(id), id);
}

function termTemplate(term: Element) {
  const template = element("term-" + term.getAttribute("data-term"));
  if (!(template instanceof HTMLTemplateElement))
    throw Error("Invalid template " + template.id);
  return template.content;
}

const menu = element("contents-button");
const nav = element("contents");
const details = [
  ...document.querySelectorAll<HTMLDetailsElement>("article details"),
];
const links = [...nav.querySelectorAll<HTMLAnchorElement>(".chapter a")].filter(
  (a) => {
    const key = decodeURIComponent(a.hash.slice(1));
    return (
      document.getElementById(key) || key === document.body.dataset.chapter
    );
  },
);
const targets = links.map(
  (a) =>
    document.getElementById(decodeURIComponent(a.hash.slice(1))) ??
    element("text"),
);
const header = required(document.querySelector("header"), "header");
const tip = element("notation");
const inspector = element("inspector");
const declaration = required(
  document.querySelector<HTMLSelectElement>("select#declaration"),
  "declaration",
);
const listing = element("listing");
const sources: Record<string, import("./document.js").Declaration> = JSON.parse(
  element("sources").textContent,
);
let inspected: HTMLAnchorElement | undefined;

function highlightCode(pre: HTMLElement, code: string) {
  const parts = code.split(
    /(\b(?:theorem|def|inductive|structure|judgement|where|by|let|have|show|fun|intro|apply|exact|cases|induction|with|obtain|abbrev|private|protected|noncomputable)\b|[∀∃λ→↔≡⊢])/u,
  );
  for (const [i, part] of parts.entries()) {
    if (i % 2) {
      const keyword = document.createElement("span");
      keyword.textContent = part;
      pre.append(keyword);
    } else pre.append(part);
  }
}

function codeBlock(code: string, selection = 0) {
  const pre = document.createElement("pre");
  if (selection === 0) {
    highlightCode(pre, code);
  } else {
    const lines = code.split("\n");
    const line = document.createElement("mark");
    highlightCode(pre, lines.slice(0, selection).join("\n") + "\n");
    highlightCode(line, lines[selection]);
    pre.append(line);
    highlightCode(pre, "\n" + lines.slice(selection + 1).join("\n"));
  }
  return pre;
}

function showInspector(open: boolean) {
  if (!inspected || open === !inspector.hidden) return;
  const top = inspected.getBoundingClientRect().top;
  inspector.hidden = !open;
  highlight();
  const bottom =
    open && inspector.offsetWidth === document.documentElement.clientWidth
      ? inspector.getBoundingClientRect().top
      : innerHeight;
  const target = open
    ? Math.max(header.offsetHeight + 12, Math.min(top, bottom - 48))
    : top;
  window.scrollBy(0, inspected.getBoundingClientRect().top - target);
}

function inspect(link: HTMLAnchorElement) {
  inspected?.removeAttribute("aria-current");
  inspected = link;
  link.setAttribute("aria-current", "true");
  element("source").setAttribute("href", link.href);
  const parent = required(link.parentElement, "declaration container");
  const links = [
    ...parent.querySelectorAll<HTMLAnchorElement>(":scope > .lean"),
  ];
  declaration.replaceChildren(
    ...links.map((a) => new Option(sources[a.href].decl, a.href)),
  );
  declaration.value = link.href;
  declaration.onchange = () => inspect(links[declaration.selectedIndex]);
  declaration.hidden = links.length === 1;
  const { code, selection } = sources[link.href];
  const proof = /\btheorem\b/.test(code.split("\n")[0])
    ? code.search(/:=|\n +\| /)
    : -1;
  listing.replaceChildren(
    codeBlock(proof < 0 ? code : code.slice(0, proof).trimEnd(), selection),
  );
  if (proof >= 0) {
    const details = document.createElement("details");
    const summary = document.createElement("summary");
    summary.textContent = "Proof";
    details.append(summary, codeBlock(code.slice(proof)));
    listing.append(details);
  }
  showInspector(true);
  const target = listing.querySelector("mark");
  listing.scrollTop = target
    ? listing.scrollTop +
      target.getBoundingClientRect().top -
      listing.getBoundingClientRect().top -
      listing.clientHeight / 2
    : 0;
}

function closeInspector() {
  if (!inspected) return;
  showInspector(false);
  inspected.removeAttribute("aria-current");
  inspected.focus({ preventScroll: true });
}

element("close-inspector").onclick = closeInspector;
document.addEventListener("click", (event) => {
  if (!(event.target instanceof Element)) return;
  const link = event.target.closest<HTMLAnchorElement>("a.lean");
  if (!link || event.ctrlKey || event.metaKey || event.shiftKey || event.altKey)
    return;
  event.preventDefault();
  inspect(link);
  element("close-inspector").focus({ preventScroll: true });
});
document.addEventListener("keydown", (event) => {
  if (
    event.key === "Escape" &&
    !document.querySelector(":popover-open") &&
    !inspector.hidden &&
    tip.hidden &&
    !nav.classList.contains("open")
  )
    closeInspector();
});
let active: Element | null = null;
let delay: number | undefined;
let touch = false;

function dismiss() {
  clearTimeout(delay);
  active?.classList.remove("active");
  active?.removeAttribute("aria-describedby");
  active = null;
  tip.classList.remove("preview");
  tip.hidden = true;
}

function describe(term: Element) {
  dismiss();
  active = term;
  term.classList.add("active");
  term.setAttribute("aria-describedby", tip.id);
  tip.replaceChildren(termTemplate(term).cloneNode(true));
  position(term);
}

function position(term: Element) {
  tip.hidden = false;
  const rect = term.getBoundingClientRect();
  const x = rect.left + (rect.width - tip.offsetWidth) / 2;
  const above = rect.top - tip.offsetHeight - 9;
  const below = rect.bottom + 9;
  const y =
    above >= header.offsetHeight || below + tip.offsetHeight > innerHeight
      ? above
      : below;
  tip.style.left =
    Math.max(
      12,
      Math.min(x, document.documentElement.clientWidth - tip.offsetWidth - 12),
    ) + "px";
  tip.style.top =
    Math.max(12, Math.min(y, innerHeight - tip.offsetHeight - 12)) + "px";
}

async function preview(link: HTMLAnchorElement) {
  dismiss();
  active = link;
  const key = link.dataset.preview!;
  if (key === "index") return dismiss();
  let tree = document.getElementById(key);
  if (!tree) {
    const response = await fetch(link.href);
    if (!response.ok)
      throw Error("Cannot preview " + link.href + ": " + response.status);
    const page = new DOMParser().parseFromString(
      await response.text(),
      "text/html",
    );
    tree = required(page.getElementById(key), key);
  }
  if (active !== link) return;
  const copy = tree.cloneNode(true) as HTMLElement;
  copy
    .querySelectorAll("details, .lean, aside, .block, .tree, .rules")
    .forEach((el) => el.remove());
  if (!copy.textContent.trim()) return dismiss();
  tip.classList.add("preview");
  copy.removeAttribute("id");
  copy.inert = true;
  tip.replaceChildren(copy);
  link.setAttribute("aria-describedby", tip.id);
  position(link);
}

document.addEventListener("pointerover", (event) => {
  if (event.pointerType === "touch" || !(event.target instanceof Element))
    return;
  const link = event.target.closest<HTMLAnchorElement>("a[data-preview]");
  if (link) {
    clearTimeout(delay);
    if (active !== link) delay = window.setTimeout(() => preview(link), 300);
    return;
  }
  const term = event.target.closest("[data-term]");
  if (!term && !tip.contains(event.target)) return;
  clearTimeout(delay);
  if (term && term !== active)
    delay = window.setTimeout(() => describe(term), 240);
});
document.addEventListener("pointerout", (event) => {
  if (event.pointerType === "touch" || !(event.target instanceof Element))
    return;
  if (event.target.closest("[data-term], #notation, [data-preview]")) {
    clearTimeout(delay);
    delay = window.setTimeout(dismiss, 180);
  }
});
document.addEventListener("pointerdown", (event) => {
  touch = event.pointerType === "touch";
  if (
    !(event.target instanceof Element) ||
    !event.target.closest("[data-term], #notation")
  )
    dismiss();
});
document.addEventListener("focusin", (event) => {
  if (!(event.target instanceof Element)) return;
  const term = event.target.closest("[data-term]");
  if (term && term.matches(":focus-visible")) describe(term);
  else if (!term && !tip.contains(event.target)) dismiss();
});
document.addEventListener("click", (event) => {
  if (!(event.target instanceof Element)) return;
  const term = event.target.closest("[data-term]");
  if (term) {
    event.preventDefault();
    if (touch && event.detail) describe(term);
    else {
      const link = required(
        termTemplate(term).querySelector("a"),
        "notation link",
      );
      location.href = link.href;
      dismiss();
    }
  } else if (event.target.closest("#notation a")) dismiss();
});
document.addEventListener("keydown", (event) => {
  if (event.key === "Escape") dismiss();
  if (
    event.key === "Enter" &&
    event.target instanceof Element &&
    event.target.matches("[data-term]")
  ) {
    event.preventDefault();
    describe(event.target);
    required(tip.querySelector("a"), "notation link").click();
  }
});
window.addEventListener("resize", dismiss);
document.addEventListener(
  "scroll",
  (event) => {
    if (active && event.target !== tip && event.target !== nav) dismiss();
  },
  true,
);
let current: HTMLAnchorElement | undefined;

function contents(open: boolean) {
  nav.classList.toggle("open", open);
  menu.setAttribute("aria-expanded", String(open));
  if (open) reveal();
}

function reveal() {
  if (!current || !nav.clientHeight) return;
  const top =
    current.getBoundingClientRect().top - nav.getBoundingClientRect().top;
  if (top < 24 || top > nav.clientHeight - 56)
    nav.scrollTop += top - nav.clientHeight / 3;
}

function highlight() {
  if (!links.length) return;
  const end =
    window.innerHeight + window.scrollY >=
    document.documentElement.scrollHeight - 1;
  const offset = header.offsetHeight + 48;
  const next =
    links[
      end
        ? links.length - 1
        : Math.max(
            0,
            targets.findLastIndex(
              (el) => el.getBoundingClientRect().top <= offset,
            ),
          )
    ];
  if (next === current) return;
  current?.removeAttribute("aria-current");
  current?.parentElement?.classList.remove("active");
  current = next;
  current.setAttribute("aria-current", "location");
  required(current.parentElement, "chapter").classList.add("active");
  reveal();
}

element("search-button").onclick = () => {
  document.dispatchEvent(
    new KeyboardEvent("keydown", { key: "k", ctrlKey: true }),
  );
};

menu.onclick = () => contents(!nav.classList.contains("open"));
nav.onclick = (event) => {
  if (event.target instanceof Element && event.target.closest("a"))
    contents(false);
};
document.addEventListener("keydown", (event) => {
  if (event.key === "Escape" && nav.classList.contains("open")) {
    contents(false);
    menu.focus();
  }
});

const singleParagraphs = details.flatMap((d) => {
  const p = d.querySelector("p:only-child");
  if (!p) return [];
  const line = p.cloneNode(true) as HTMLParagraphElement;
  line.className = "short-proof";
  return [{ d, line, article: required(d.parentElement, "proof container") }];
});

function layoutProofs() {
  for (const { line, article } of singleParagraphs) {
    line.classList.add("measuring");
    if (!line.isConnected) article.append(line);
  }
  const fits = singleParagraphs.map(
    ({ line }) => line.scrollWidth <= line.clientWidth,
  );
  singleParagraphs.forEach(({ line, d, article }, i) => {
    line.classList.remove("measuring");
    if (fits[i]) d.remove();
    else {
      line.remove();
      if (!d.isConnected) article.append(d);
    }
  });
}

const drawTrees = new ResizeObserver((entries) => {
  for (const { target } of entries) {
    const box = target.getBoundingClientRect();
    if (!box.width) continue;
    const edges = [];
    for (const node of target.querySelectorAll("li")) {
      const parent = required(
        node.firstElementChild,
        "tree label",
      ).getBoundingClientRect();
      for (const child of node.querySelectorAll(":scope > ul > li > span")) {
        const label = child.getBoundingClientRect();
        edges.push(
          "M" +
            (parent.left + parent.width / 2 - box.left) +
            " " +
            (parent.bottom - box.top) +
            "L" +
            (label.left + label.width / 2 - box.left) +
            " " +
            (label.top - box.top),
        );
      }
    }
    required(target.querySelector("path"), "tree edges").setAttribute(
      "d",
      edges.join(" "),
    );
  }
});
for (const tree of document.querySelectorAll(".tree")) drawTrees.observe(tree);

document.body.classList.add("ready");
let proofWidth = 0;
new ResizeObserver(([entry]) => {
  if (proofWidth !== entry.contentRect.width) {
    proofWidth = entry.contentRect.width;
    layoutProofs();
  }
  highlight();
}).observe(required(document.querySelector("main"), "main"));
window.addEventListener("scroll", highlight, { passive: true });
function openExample() {
  const target = document.querySelector<HTMLDetailsElement>(
    "details.example:target",
  );
  if (target) target.open = true;
}
window.addEventListener("hashchange", openExample);
openExample();
const initial = location.hash;
document.fonts.ready.then(() => {
  layoutProofs();
  highlight();
  if (initial && initial === location.hash)
    document
      .getElementById(decodeURIComponent(initial.slice(1)))
      ?.scrollIntoView();
});
