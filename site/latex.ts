import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { arity, formulaText, type Formula, type Macros } from "./formula.js";
import type { Block, Book, Branch, Reference, Rule, Text } from "./document.js";

const output = "site/build/latex";
const tex = String.raw;
const escape = (s: string) =>
  s.replace(
    /[\\{}#$%&_~^]/g,
    (c) =>
      ({
        "\\": "\\textbackslash{}",
        "~": "\\textasciitilde{}",
        "^": "\\textasciicircum{}",
      })[c] ?? "\\" + c,
  );
const url = (s: string) => s.replace(/[%#]/g, "\\$&");
const links = (item: { urls: string[] }) =>
  item.urls.map((u) => "\\leanlink{" + url(u) + "}").join("\\allowbreak\\,");

function renderer(macros: Macros) {
  const command = (cmd: string) =>
    Object.hasOwn(macros, cmd) ? "\\ml" + cmd.slice(1) : cmd;
  const math = (formula: Formula) => formulaText(formula, command);
  const definitions = Object.entries(macros).map(([cmd, value]) => {
    const n = arity(value);
    return (
      "\\newcommand{" +
      command(cmd) +
      "}" +
      (n ? "[" + n + "]" : "") +
      "{" +
      value.replace(/\\[a-zA-Z]+/g, command) +
      "}"
    );
  });

  function inline(tokens: Text): string {
    return tokens
      .map((part) => {
        if ("text" in part) return escape(part.text);
        if ("math" in part) return "\\(" + math(part.math) + "\\)";
        if ("emph" in part) return "\\emph{" + inline(part.emph) + "}";
        if ("judgement" in part)
          return "\\fbox{\\(" + math(part.judgement) + "\\)}";
        if ("cite" in part) return "\\cite{" + part.cite.join(",") + "}";
        if ("link" in part) {
          const dest = part.link.url;
          const target = dest.startsWith("#")
            ? "\\hyperref[" + dest.slice(1) + "]"
            : "\\href{" + url(dest) + "}";
          return target + "{" + inline(part.link.content) + "}";
        }
        return "\\texttt{" + escape(part.code) + "}";
      })
      .join("");
  }

  function rule(item: Rule) {
    const title = escape(item.title).replace(
      /\p{Script=Greek}/gu,
      (c) => "\\(" + c + "\\)",
    );
    const above = item.premises
      .map((row) => row.map(math).join("\\quad "))
      .join("\\\\\n");
    return tex`\inference{${title}}{${above}}{${math(item.conclusion)}}{\phantomsection\label{${item.id}}${links(item)}}`;
  }

  function branch({ formula, children }: Branch): string {
    return (
      "[{\\(" + math(formula) + "\\)}" + children.map(branch).join("") + "]"
    );
  }

  function block(node: Block, note = ""): string {
    if (node.type === "interface")
      return (
        "\\subsection{" +
        escape(node.title) +
        "}\\label{" +
        node.id +
        "}\n" +
        blocks(node.content)
      );
    if (node.type === "tree") {
      const tree =
        "\\begin{forest}for tree={parent anchor=south,child anchor=north,l sep=1.6em,s sep=1.4em}\n" +
        branch(node.root) +
        "\n\\end{forest}";
      const app = node.application;
      const display = app
        ? "\\(" +
          math(app.head) +
          "\\left(\\vcenter{\\hbox{" +
          tree +
          "}}\\right)\\," +
          math(app.tail) +
          "\\)"
        : tree;
      return (
        "\\begin{center}\\begin{adjustbox}{max width=\\linewidth}" +
        display +
        "\\end{adjustbox}\\end{center}"
      );
    }
    if (node.type === "example")
      return (
        "\\begin{example}[" +
        escape(node.title) +
        "]\\label{" +
        node.id +
        "}\n" +
        blocks(node.content) +
        "\n\\end{example}"
      );
    if (node.type === "rule") return rule(node);
    if (node.type === "display")
      return "\\[\n" + math(node.formula).trim() + "\n\\]";
    if (node.type === "paragraph") return inline(node.text) + note;
    if (node.type === "list")
      return (
        "\\begin{itemize}\n" +
        node.items.map((item) => "\\item " + inline(item)).join("\n") +
        "\n\\end{itemize}" +
        note
      );
    if (node.type === "annotated") {
      const footnote =
        "\\footnote{\\textbf{Formalisation.} " +
        links(node) +
        " " +
        inline(node.note) +
        "}";
      return block(node.body, footnote);
    }
    const { kind, title, id, statement, proof } = node;
    const env = kind.toLowerCase();
    let text =
      "\\Needspace{4\\baselineskip}\n\\begin{" +
      env +
      "}[" +
      escape(title) +
      "]\\label{" +
      id +
      "}\n" +
      links(node) +
      " " +
      inline(statement) +
      note +
      "\n" +
      blocks(node.body) +
      "\n\\end{" +
      env +
      "}";
    if (proof.length)
      text += "\n\\begin{proof}\n" + blocks(proof) + "\n\\end{proof}";
    return text;
  }

  function blocks(nodes: Block[]) {
    const paragraphs = [];
    for (let i = 0; i < nodes.length;) {
      if (nodes[i].type !== "rule") {
        paragraphs.push(block(nodes[i++]));
        continue;
      }
      const rules = [];
      while (nodes[i]?.type === "rule") rules.push(block(nodes[i++]));
      paragraphs.push(
        "\\begin{rules}\n" + rules.join("\\hspace{1.6em}\n") + "\n\\end{rules}",
      );
    }
    return paragraphs.join("\n\n");
  }

  function body(doc: Book) {
    const intro = doc.introduction;
    const heading = escape(intro.titleString);
    const parts = [
      "\\section*{" + heading + "}\\phantomsection\\label{" + intro.id + "}",
      "\\addcontentsline{toc}{section}{" + heading + "}",
      blocks(intro.content),
    ];
    for (const part of doc.subParts) {
      const name = escape(part.titleString);
      parts.push(
        "\\clearpage\n\\phantomsection\\addcontentsline{toc}{part}{" +
          name +
          "}\n\\part*{" +
          name +
          "}",
      );
      for (const section of part.subParts) {
        parts.push(
          "\\section{" +
            escape(section.titleString) +
            "}\\label{" +
            section.id +
            "}",
        );
        parts.push(blocks(section.content));
        for (const sub of section.subParts) {
          parts.push(
            "\\subsection{" +
              escape(sub.titleString) +
              "}\\label{" +
              sub.id +
              "}",
          );
          parts.push(blocks(sub.content));
        }
      }
    }
    for (const section of doc.backmatter) {
      const name = escape(section.titleString);
      parts.push(
        "\\clearpage\n\\section*{" +
          name +
          "}\\phantomsection\\label{" +
          section.id +
          "}",
        "\\addcontentsline{toc}{part}{" + name + "}",
        blocks(section.content),
      );
    }
    parts.push(
      "\\clearpage\n\\section*{References}\\phantomsection\\label{references}",
      "\\addcontentsline{toc}{part}{References}",
      "\\printbibliography[heading=none]",
    );
    return parts.join("\n\n");
  }

  return { inline, body, definitions };
}

export function writeTeX(
  doc: Book,
  entries: [string, Reference][],
  macros: Macros,
) {
  const { inline, body, definitions } = renderer(macros);
  const bib = entries.map(
    ([key, { label, text }]) =>
      "@misc{" +
      key +
      ",\n  sortkey = {" +
      label.slice(-4) +
      " " +
      escape(label) +
      "},\n  shorthand = {" +
      escape(label) +
      "},\n  note = {" +
      inline(text) +
      "}\n}\n",
  );
  const template = readFileSync("site/template.tex", "utf8");
  const result = template
    .replaceAll("@@title@@", () => escape(doc.titleString))
    .replace("@@macros@@", () => definitions.join("\n"))
    .replace("@@body@@", () => body(doc));
  mkdirSync(output, { recursive: true });
  writeFileSync(output + "/metalean.bib", bib.join("\n"));
  writeFileSync(output + "/metalean.tex", result);
}
