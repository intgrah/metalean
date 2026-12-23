import {
  readFileSync,
  writeFileSync,
  mkdirSync,
  copyFileSync,
  cpSync,
} from "node:fs";
import katex from "katex";
import { notation } from "./notation.js";
import { writeTeX } from "./latex.js";
import { grammar, typeset, formulaText, type Formula } from "./formula.js";
import { load, type CheerioAPI } from "cheerio";
import { prepare, type Declaration } from "./document.js";

const repo =
  "https://github.com/" + (process.env.GITHUB_REPOSITORY || "intgrah/metalean");
const rev = process.env.GITHUB_SHA || "master";
const api = process.env.GITHUB_ACTIONS
  ? "docs/"
  : "https://intgrah.github.io/metalean/docs/";
const out = "site/build/html";
const read = (path: string) => readFileSync(path, "utf8");
const escape = (text: string) =>
  text
    .replaceAll("&", "&amp;")
    .replaceAll("<", "&lt;")
    .replaceAll(">", "&gt;")
    .replaceAll('"', "&quot;");
const slug = (title: string) =>
  title
    .toLowerCase()
    .replace(/[^\p{L}\d]+/gu, "-")
    .replace(/-$/, "");
const ids = new Set<string>();
const labels = new Map<string, string>();
const files = new Map<string, string[]>();
const declarations = new Map<string, Declaration>();
const macros = {
  "\\J": "Ε[\\Gamma]\\vdash",
  "\\at": "Ε[#1]\\vdash",
  "\\ext": "Ε[\\Gamma,x:#1]\\vdash",
  "\\univs": ".\\{#1\\}",
  "\\usub": "\\{#1/#2\\}",
  "\\S": "\\mathsf{Sort}_{#1}",
  "\\Prop": "\\mathsf{Prop}",
  "\\typ": "\\,\\mathsf{type}",
  "\\ok": "\\mathsf{ok}",
  "\\imax": "\\operatorname{imax}",
  "\\prodT": "\\Pi x:#1.\\,#2",
  "\\lam": "\\lambda x:#1.\\,#2",
  "\\nf": "\\operatorname{nf}",
  "\\sem": "\\llbracket #1\\rrbracket",
  "\\Eq": "\\mathsf{Eq}",
  "\\im": "\\operatorname{im}",
  "\\ctor": "I_{#1}.\\text{ctor}_{#2}",
  "\\rec": "I_{#1}.\\text{rec}",
  "\\proj": "\\text{.}#1",
  "\\Quot": "\\text{Quot}",
  "\\lift": "\\text{Quot.lift}",
  "\\mk": "\\text{Quot.mk}",
  "\\ind": "\\text{Quot.ind}",
  "\\env": "\\,\\mathsf{env}",
  "\\ent": "\\,\\mathsf{entry}",
  "\\inductive": "\\,\\mathsf{inductive}",
  "\\tele": "\\,\\mathsf{tel}",
  "\\pos": "\\,\\mathsf{pos}",
  "\\rel": "\\mathrel{\\sim}",
  "\\wh": "\\rightsquigarrow",
  "\\dom": "\\operatorname{dom}",
};

function render(tex: string, displayMode = false) {
  return katex
    .renderToString(tex, {
      macros,
      displayMode,
      output: "mathml",
      strict: "error",
      throwOnError: true,
    })
    .replaceAll("<mo>:</mo>", '<mo lspace="0.2778em" rspace="0.2778em">:</mo>')
    .replaceAll(/<mo([^>]*)>([⟦⟧])<\/mo>/g, '<mo$1 stretchy="false">$2</mo>')
    .replaceAll("<mo>⃗</mo>", '<mo stretchy="false" mathsize="55%">→</mo>')
    .replaceAll(
      '<mo><mi mathvariant="normal">∷</mi><mi mathvariant="normal">=</mi></mo>',
      '<mo lspace="0.2778em" rspace="0.2778em">::=</mo>',
    );
}

type Tree = {
  uri: string;
  route: string;
  title: string;
  taxon: string;
  metas: Record<string, string>;
};
const input = "site/output/metalean";
const trees: Tree[] = JSON.parse(read(input + "/forest.json"));
const manifest = new Map(trees.map((t) => [t.uri, t]));
const dependencies = (tree: Tree) => tree.metas.uses?.trim().split(/\s+/) ?? [];
const dependents = Map.groupBy(
  trees.flatMap((tree) => dependencies(tree).map((id) => ({ id, tree }))),
  (edge) => edge.id,
);
const routes = new Map(trees.map((t) => [encodeURI(t.route), t.uri]));
const page = (id: string) => load(read(input + "/" + id + "/index.html"));
const { annotate, attributes, templates } = notation(render, manifest);
let prefix = "";
const parse = grammar(macros);

function math(formula: Formula, displayMode = false) {
  const tex = formulaText(formula);
  const html = annotate(render(tex, displayMode), prefix, tex, formula.key);
  return formula.key
    ? "<span" + attributes(formula.key) + ">" + html + "</span>"
    : html;
}

function anchor(tree: string, rule?: string) {
  const id = rule === undefined ? tree : ruleId(tree, rule);
  if (!id || ids.has(id)) throw Error("Duplicate or missing anchor: " + id);
  ids.add(id);
  return id;
}

type Position = {
  module: string;
  decl: string;
  line: number;
  start: number;
  end: number;
};
const positions: Position[] = JSON.parse(read("site/build/sources.json"));
const index = Map.groupBy(positions, (p) => p.decl);

function source(decl: string) {
  const matches = index.get(decl);
  if (matches?.length !== 1)
    throw Error("Expected one Lean declaration: " + decl);
  const { module, line, start, end } = matches[0];
  const path = module.replaceAll(".", "/") + ".lean";
  const lines = files.get(path) ?? read(path).split("\n");
  files.set(path, lines);
  const url = repo + "/blob/" + rev + "/" + path + "#L" + line;
  const code = lines.slice(start - 1, end).join("\n");
  declarations.set(url, { decl, code, selection: line - start });
  return url;
}

function lean(url: string, title: string, i: number) {
  const label = escape(title) + " · Lean " + (i + 1);
  return (
    '<a class="lean" aria-label="' +
    label +
    '" href="' +
    url +
    '"><svg aria-hidden="true" viewBox="0 0 12 12" fill="currentColor"><path fill-rule="evenodd" d="M0 0H12V12H0ZM1 1H11V11H1ZM3.64 3.12H4.64V8.32H8.53V9.32H3.64Z"/></svg></a>'
  );
}

function prose(text: string) {
  return escape(text).replaceAll("η", () => render("η"));
}

function judgement(formula: Formula) {
  const tex = formulaText(formula);
  const terms = formula.sides.map(
    (side) =>
      "<span>" +
      annotate(render(typeset(side)), prefix, tex, formula.key) +
      "</span>",
  );
  return (
    '<div class="judgement"' +
    attributes(formula.key) +
    ">" +
    terms.join("") +
    "</div>"
  );
}

const root = page("index");
const chapters = new Map<string, string>();
const numbers = new Map<string, number>();
const rules = new Map<string, string>();
const assertions = new Set([
  "Definition",
  "Example",
  "Theorem",
  "Lemma",
  "Corollary",
  "Proposition",
]);
const title = (id: string) => manifest.get(id)!.title.split(" › ").at(-1)!;
const address = (route: string) => {
  const id = routes.get(route);
  if (!id) throw Error("Unknown Forester route " + route);
  return id;
};
const ruleId = (chapter: string, name: string) => slug(chapter + "-" + name);
const references = trees
  .filter(
    (t) =>
      t.taxon === "Reference" && root('cite a[href="' + t.route + '"]').length,
  )
  .sort((a, b) => a.title.slice(-4).localeCompare(b.title.slice(-4)));

root("article > section [data-taxon=Chapter]").each((i, node) => {
  const chapter = root(node);
  const id = address(chapter.children("header").find(".slug").attr("href")!);
  numbers.set(id, i + 1);
  let number = 0;
  chapter.find(".slug").each((_, link) => {
    const key = address(root(link).attr("href")!);
    const { taxon } = manifest.get(key)!;
    chapters.set(key, id);
    if (assertions.has(taxon))
      labels.set(key, taxon + " " + (i + 1) + "." + ++number);
  });
  chapter.find("rule").each((_, rule) => {
    const name = root(rule).attr("title")!;
    const key = ruleId(id, name);
    if (rules.has(key)) throw Error("Duplicate rule " + key);
    rules.set(key, id);
    labels.set(key, "Rule " + name);
  });
});

const nav =
  root("#toc > div > ul > li")
    .toArray()
    .map((part) => {
      const entry = root(part).children(".bullet");
      const key = entry.attr("href");
      const id = key && routes.get(key);
      if (
        id &&
        ["Introduction", "Backmatter"].includes(manifest.get(id)!.taxon)
      ) {
        return (
          '<div class="chapter"><a href="#' +
          id +
          '">' +
          escape(title(id)) +
          "</a></div>"
        );
      }
      const group = root(part).children(".bullet").attr("title")!;
      const links = root(part)
        .children("ul")
        .children("li")
        .toArray()
        .map((chapter) => {
          const items = root(chapter)
            .find(".bullet")
            .toArray()
            .map((link) => {
              const id = address(root(link).attr("href")!);
              if (
                !["Chapter", "Section", "Interface"].includes(
                  manifest.get(id)!.taxon,
                )
              )
                return "";
              const n = numbers.get(id);
              return (
                '<a href="#' +
                id +
                '">' +
                (n ? "<span>" + n + "</span>" : "") +
                escape(title(id)) +
                "</a>"
              );
            });
          return '<div class="chapter">' + items.join("") + "</div>";
        });
      return "<h2>" + escape(group) + "</h2>" + links.join("");
    })
    .join("") +
  '<div class="chapter"><a href="#references">References</a></div>';

function leanLinks(names: string | undefined, title: string) {
  return (
    names
      ?.trim()
      .split(/\s+/)
      .map((name, i) => lean(source(name), title, i))
      .join(" ") ?? ""
  );
}

function typesetPage($: CheerioAPI) {
  const content = $("article > section.block");
  const chapter = (node: typeof content) =>
    chapters.get(node.closest("section.block").attr("id")!) ?? "";
  content.find("rule").each((_, node) => {
    const rule = $(node);
    prefix = chapter(rule);
    const name = rule.attr("title")!;
    const key = ruleId(prefix, name);
    const links = leanLinks(rule.attr("lean"), name);
    const label = escape(name).replace(/\p{Script=Greek}/gu, (symbol) =>
      render(symbol),
    );
    const row = (el: typeof rule) =>
      el
        .children("[data-tex]")
        .toArray()
        .map((e) => judgement(parse($(e).attr("data-tex")!.trim(), prefix)))
        .join("");
    const premises = rule
      .children("row")
      .toArray()
      .map((r) => '<div class="premises">' + row($(r)) + "</div>")
      .join("");
    const conclusion = row(rule.children("conclusion"));
    const group = rule.prev(".rules");
    const html =
      '<div class="rule" id="' +
      key +
      '"><div class="above">' +
      premises +
      '</div><div class="rule-title"><a href="#' +
      key +
      '">' +
      label +
      "</a>&nbsp;" +
      links +
      '</div><div class="below">' +
      conclusion +
      "</div></div>";
    if (group.length) {
      group.append(html);
      rule.remove();
    } else rule.replaceWith('<div class="rules">' + html + "</div>");
  });
  content.find("[data-tex]").each((_, node) => {
    const el = $(node);
    prefix = chapter(el);
    const display = el.attr("data-display") === "block";
    const html = math(parse(el.attr("data-tex")!.trim(), prefix), display);
    el.replaceWith(display ? '<div class="display">' + html + "</div>" : html);
  });
  content.find("judgement").addClass("judgement-form");
  content.find("cite").addClass("cite").prepend("[").append("]");
  content.find("diagram").each((_, node) => {
    const diagram = $(node);
    diagram.find("branch").each((_, b) => {
      const branch = $(b);
      branch.children("branch").wrapAll("<ul></ul>");
      branch.contents().not("ul").wrapAll("<span></span>");
      b.tagName = "li";
    });
    const tree = diagram.children("li").wrap("<ul></ul>").parent();
    if (diagram.children().length > 1)
      tree.wrap('<div class="tree-argument"></div>');
    diagram.addClass("tree").prepend('<svg aria-hidden="true"><path/></svg>');
  });
  content.find("proof").each((_, node) => {
    $(node).replaceWith(
      "<details open><summary>Proof</summary><div>" +
        $(node).html() +
        "</div></details>",
    );
  });
  content.find("note").each((_, node) => {
    const note = $(node);
    const links = leanLinks(note.attr("lean"), "Formalisation");
    note
      .prev()
      .wrap('<div class="annotated"></div>')
      .after(
        "<aside><strong>Formalisation.</strong> " +
          links +
          " " +
          note.html() +
          "</aside>",
      );
    note.remove();
  });
}

const template = read("site/template.html");
function publish(tree: Tree) {
  const { uri: id } = tree;
  const home = id === "index";
  const base = home ? "./" : "../";
  const $ = home ? root : page(id);
  declarations.clear();
  const content = $("article > section.block");
  const href = (key: string): string => {
    if (rules.has(key)) return (home ? "" : href(rules.get(key)!)) + "#" + key;
    if (!manifest.has(key)) throw Error("Unknown tree " + key);
    return base + (key === "index" ? "" : key + "/");
  };
  const links = (keys: string[]) =>
    keys
      .map(
        (key) =>
          '<li><a href="' +
          href(key) +
          '" data-preview="' +
          key +
          '">' +
          escape(manifest.get(key)!.title) +
          "</a></li>",
      )
      .join("");
  const related = (label: string, keys: string[]) =>
    keys.length
      ? "<h2>" + escape(label) + "</h2><ul>" + links(keys) + "</ul>"
      : "";
  const users = dependents.get(id)?.map((edge) => edge.tree.uri) ?? [];
  let back = related("Uses", dependencies(tree)) + related("Used by", users);
  $("article > footer > section").each((_, node) => {
    const keys = $(node)
      .find("> .mainmatter > section > header .slug")
      .toArray()
      .map((a) => address($(a).attr("href")!));
    const heading = $(node).children("header").text().trim();
    back += related(
      heading,
      heading === "Backlinks" ? keys.filter((k) => !users.includes(k)) : keys,
    );
  });
  content
    .find("section.block")
    .add(content)
    .each((_, node) => {
      const block = $(node);
      if (block.attr("data-taxon") === "Part") {
        block.children("header").remove();
        return;
      }
      const key = address(block.children("header").find(".slug").attr("href")!);
      block.attr("id", key);
      block.children("header").remove();
    });
  typesetPage($);
  content.find("a[href]").each((_, node) => {
    const a = $(node);
    const route = a.attr("href")!;
    if (routes.has(route)) {
      const target = address(route);
      a.attr("href", href(target)).attr("data-preview", target);
    }
  });
  content
    .find("section.block")
    .add(content)
    .each((_, node) => {
      const block = $(node);
      const key = block.attr("id")!;
      const body = block.children(".mainmatter");
      if (block.attr("data-taxon") === "Part" || key === "index") {
        if (key !== "index") block.replaceWith(body.contents());
        return;
      }
      const { taxon, metas } = manifest.get(key)!;
      const name = title(key);
      const link = href(key);
      const label = labels.get(key);
      body.replaceWith(body.contents());
      if (taxon === "Introduction" || taxon === "Backmatter") {
        block.prepend(
          '<h1><a href="' + link + '">' + prose(name) + "</a></h1>",
        );
        if (taxon === "Introduction")
          block.prepend(
            '<div class="byline">Jeremy Chen, University of Cambridge</div>',
          );
      } else if (taxon === "Chapter") {
        block.prepend(
          '<h1><a href="' +
            link +
            '"><span>' +
            numbers.get(key) +
            "</span>" +
            prose(name) +
            "</a></h1>",
        );
      } else if (taxon === "Example") {
        node.tagName = "details";
        block.addClass("example").prop("open", key === id);
        block.prepend(
          '<summary><a class="number" href="' +
            link +
            '">' +
            label +
            "</a> (" +
            prose(name) +
            ")</summary>",
        );
      } else if (label) {
        node.tagName = "article";
        const sourceLinks = leanLinks(metas.lean, name);
        const heading =
          '<a class="number" href="' +
          link +
          '">' +
          label +
          "</a> <strong>(" +
          prose(name) +
          ")</strong>" +
          (sourceLinks ? " " + sourceLinks : "") +
          ". ";
        const first = block.children().first();
        if (first.is("p")) first.prepend(heading);
        else block.prepend("<p>" + heading + "</p>");
      } else {
        node.tagName = "div";
        if (taxon === "Interface") block.addClass("interface");
        if (key === id || taxon !== "Interface") {
          const h = key === id ? "h1" : "h2";
          block.prepend(
            "<" +
              h +
              '><a href="' +
              link +
              '">' +
              prose(name) +
              "</a></" +
              h +
              ">",
          );
        }
      }
    });
  let body = home ? content.children(".mainmatter").html()! : $.html(content);
  if (home) {
    body +=
      '<section id="references"><h1>References</h1><ul class="references">';
    for (const ref of references) {
      const entry = page(ref.uri);
      body +=
        '<li id="' +
        ref.uri +
        '"><strong><a data-preview="' +
        ref.uri +
        '" href="' +
        href(ref.uri) +
        '">[' +
        escape(ref.title) +
        "]</a></strong> " +
        entry("article > section > .mainmatter > p").html() +
        "</li>";
    }
    body += "</ul></section>";
  }
  if (back) body += '<div class="related">' + back + "</div>";
  body += templates(labels, escape, href);
  const sources = JSON.stringify(Object.fromEntries(declarations)).replaceAll(
    "<",
    "\\u003c",
  );
  const values: Record<string, string> = {
    title: title("index"),
    repo,
    rev,
    api: process.env.GITHUB_ACTIONS ? base + api : api,
    body,
    home: home ? "#top" : base,
    nav: home ? nav : nav.replaceAll('href="#', 'href="../#'),
    sources,
  };
  $('head link, head script[src$="/katex.min.js"]').remove();
  $("head script:not([src])").text(
    "window.manifestHref = '" + base + "forest.json'",
  );
  $('head script[src$="/min.js"]').attr("src", base + "min.js");
  $("head").append(
    '<link rel="stylesheet" href="' +
      base +
      'style.css"><script defer src="' +
      base +
      'page.js"></script>',
  );
  $("body")
    .attr("id", "top")
    .attr("data-chapter", chapters.get(id) ?? id);
  $("#main-wrapper").html(
    template.replace(/@@(\w+)@@/g, (_, key: string) => {
      if (!Object.hasOwn(values, key))
        throw Error("Unknown template variable: " + key);
      return values[key];
    }),
  );
  const dir = home ? out : out + "/" + id;
  mkdirSync(dir, { recursive: true });
  writeFileSync(dir + "/index.html", $.html());
}

mkdirSync(out, { recursive: true });
copyFileSync("site/Gemfile", out + "/Gemfile");
copyFileSync(input + "/style.css", out + "/style.css");
copyFileSync(new URL("page.js", import.meta.url), out + "/page.js");
cpSync(input + "/fonts", out + "/fonts", { recursive: true });
for (const tree of trees) publish(tree);
writeFileSync(
  out + "/forest.json",
  JSON.stringify(
    trees.map((tree) => ({
      ...tree,
      route:
        (process.env.GITHUB_ACTIONS
          ? tree.route.slice(0, -tree.uri.length)
          : "/") + (tree.uri === "index" ? "" : tree.uri + "/"),
    })),
  ),
);

if (process.argv[2] === "pdf") {
  const { doc, bibliography } = prepare(parse, anchor, source);
  writeTeX(
    doc,
    references.map(({ uri }) => [
      uri.slice(4),
      bibliography.get(uri.slice(4))!,
    ]),
    macros,
  );
}
