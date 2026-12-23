import type { Formula } from "./formula.js";
import type { Element } from "@xmldom/xmldom";
import { children, field, forest, main, meta } from "./forest.js";

export type Declaration = { decl: string; code: string; selection: number };
type Inline =
  | { text: string }
  | { code: string }
  | { emph: Text }
  | { judgement: Formula }
  | { math: Formula }
  | { cite: string[] }
  | { link: { url: string; content: Text } };

export type Text = Inline[];
export type Reference = { label: string; text: Text };
type Named = { title: string; id: string; urls: string[] };
export type Rule = Named & {
  type: "rule";
  premises: Formula[][];
  conclusion: Formula;
};
export type Branch = { formula: Formula; children: Branch[] };
export type Block =
  | Rule
  | { type: "interface"; id: string; title: string; content: Block[] }
  | {
      type: "tree";
      root: Branch;
      application?: { head: Formula; tail: Formula };
    }
  | { type: "example"; title: string; id: string; content: Block[] }
  | { type: "paragraph"; text: Text }
  | { type: "list"; items: Text[] }
  | { type: "display"; formula: Formula }
  | { type: "annotated"; urls: string[]; body: Block; note: Text }
  | (Named & {
      type: "assertion";
      kind: string;
      statement: Text;
      body: Block[];
      proof: Block[];
      uses: string[];
    });
type Section = { id: string; titleString: string; content: Block[] };
type Part = {
  titleString: string;
  subParts: (Section & { subParts: Section[] })[];
};
export type Book = {
  titleString: string;
  introduction: Section;
  subParts: Part[];
  backmatter: Section[];
};

export function prepare(
  parse: (tex: string, chapter: string) => Formula,
  anchor: (tree: string, rule?: string) => string,
  source: (ref: string) => string,
) {
  const root = forest("index");
  const title = (node: Element) => field(node, "title");
  const id = (node: Element) => field(node, "display-uri");
  const taxon = (node: Element) => field(node, "taxon");
  const urls = (names: string | null | undefined) =>
    names ? names.trim().split(/\s+/).map(source) : [];
  let chapter = "";
  function formula(node: Element) {
    if (node.tagName !== "fr:tex") throw Error("Expected mathematics: " + node);
    return parse(node.textContent!.trim(), chapter);
  }

  function inline(node: Element): Text {
    return Array.from(node.childNodes).map((child) => {
      if (child.nodeType === 3) return { text: child.textContent! };
      const el = child as Element;
      switch (el.tagName) {
        case "fr:tex":
          return { math: formula(el) };
        case "judgement":
          return { judgement: formula(children(el)[0]) };
        case "html:em":
          return { emph: inline(el) };
        case "html:code":
          return { code: el.textContent! };
        case "cite":
          return {
            cite: children(el, "fr:link").map((link) =>
              link.getAttribute("display-uri")!.slice(4),
            ),
          };
        case "fr:link": {
          const url =
            el.getAttribute("type") === "local"
              ? "#" + el.getAttribute("display-uri")
              : el.getAttribute("href")!;
          return { link: { url, content: inline(el) } };
        }
        default:
          throw Error("Unknown inline: " + child);
      }
    });
  }

  function branch(node: Element): Branch {
    return {
      formula: formula(children(node)[0]),
      children: children(node, "branch").map(branch),
    };
  }

  function blocks(nodes: Element[]) {
    const result: Block[] = [];
    for (const el of nodes) {
      const links = urls(el.getAttribute("lean"));
      switch (el.tagName) {
        case "html:p":
          result.push({ type: "paragraph", text: inline(el) });
          break;
        case "html:ul":
          result.push({
            type: "list",
            items: children(el, "html:li").map(inline),
          });
          break;
        case "fr:tex":
          result.push({ type: "display", formula: formula(el) });
          break;
        case "note": {
          const body = result.pop();
          if (!body) throw Error("Unattached note: " + el);
          result.push({
            type: "annotated",
            urls: links,
            body,
            note: inline(el),
          });
          break;
        }
        case "diagram": {
          const [head, tail] = children(el, "fr:tex");
          result.push({
            type: "tree",
            root: branch(children(el, "branch")[0]),
            application: head && { head: formula(head), tail: formula(tail) },
          });
          break;
        }
        case "rule": {
          const name = el.getAttribute("title")!;
          result.push({
            type: "rule",
            title: name,
            id: anchor(chapter, name),
            urls: links,
            premises: children(el, "row").map((row) =>
              children(row).map(formula),
            ),
            conclusion: formula(children(children(el, "conclusion")[0])[0]),
          });
          break;
        }
        case "fr:tree": {
          const named = { title: title(el), id: anchor(id(el)) };
          const content = main(el);
          const kind = taxon(el);
          if (kind === "Example" || kind === "Interface") {
            result.push({
              type: kind === "Example" ? "example" : "interface",
              ...named,
              content: blocks(content),
            });
          } else {
            const [statement, ...rest] = content;
            if (statement?.tagName !== "html:p")
              throw Error("Missing statement: " + named.title);
            const proof =
              rest.at(-1)?.tagName === "proof" ? rest.pop() : undefined;
            result.push({
              type: "assertion",
              kind,
              ...named,
              urls: urls(meta(el, "lean")),
              uses: meta(el, "uses")?.split(/\s+/) ?? [],
              statement: inline(statement),
              body: blocks(rest),
              proof: proof ? blocks(children(proof)) : [],
            });
          }
          break;
        }
        default:
          throw Error("Unknown block: " + el);
      }
    }
    return result;
  }

  function section(tree: Element, nodes: Element[]) {
    return {
      titleString: title(tree),
      id: anchor(id(tree)),
      content: blocks(nodes),
    };
  }
  const [intro, ...rest] = main(root);
  if (taxon(intro) !== "Introduction") throw Error("Expected introduction");
  const introduction = section(intro, main(intro));
  const parts = rest.filter((tree) => taxon(tree) === "Part");
  const backmatter = rest.slice(parts.length).map((tree) => {
    if (taxon(tree) !== "Backmatter") throw Error("Expected backmatter");
    return section(tree, main(tree));
  });
  const doc: Book = {
    titleString: title(root),
    introduction,
    backmatter,
    subParts: parts.map((part) => ({
      titleString: title(part),
      subParts: main(part).map((tree) => {
        chapter = id(tree);
        const nodes = main(tree);
        const first = nodes.findIndex(
          (n) => n.tagName === "fr:tree" && taxon(n) === "Section",
        );
        const split = first < 0 ? nodes.length : first;
        return {
          ...section(tree, nodes.slice(0, split)),
          subParts: nodes.slice(split).map((sub) => section(sub, main(sub))),
        };
      }),
    })),
  };
  const bibliography = new Map<string, Reference>();
  const back = children(root, "fr:backmatter")[0];
  const references = children(back, "fr:tree").find(
    (tree) => title(tree) === "References",
  )!;
  for (const ref of main(references)) {
    bibliography.set(id(ref).slice(4), {
      label: title(ref),
      text: inline(main(ref)[0]),
    });
  }
  return { doc, bibliography };
}
