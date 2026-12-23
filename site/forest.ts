import { readFileSync } from "node:fs";
import { DOMParser, type Element } from "@xmldom/xmldom";

export function forest(name: string) {
  const xml = readFileSync(
    "site/output/metalean/" + name + "/index.xml",
    "utf8",
  );
  return new DOMParser().parseFromString(xml, "application/xml")
    .documentElement!;
}

export function children(node: Element, name?: string) {
  return Array.from(node.children).filter(
    (child) => !name || child.tagName === name,
  );
}

export function main(tree: Element) {
  return children(children(tree, "fr:mainmatter")[0]);
}

function front(tree: Element, name: string) {
  return children(children(tree, "fr:frontmatter")[0], "fr:" + name);
}

export function field(tree: Element, name: string) {
  const value = front(tree, name)[0]?.textContent;
  if (!value)
    throw Error("Missing " + name + " on " + tree.toString().slice(0, 300));
  return value;
}

export function meta(tree: Element, name: string) {
  return front(tree, "meta")
    .find((node) => node.getAttribute("name") === name)
    ?.textContent?.trim();
}
