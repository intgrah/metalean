import { load } from "cheerio";
import { readFileSync } from "node:fs";

function glossary(
  manifest: Map<string, { title: string; metas: Record<string, string> }>,
) {
  const $ = load(readFileSync("site/output/metalean/glossary/index.html"));
  return $("article > section [data-taxon=Notation]")
    .toArray()
    .map((tree) => {
      const id = $(tree).find(".slug").attr("href")!.split("/").at(-1)!;
      const key = id.slice("term-".length);
      const { title, metas } = manifest.get(id)!;
      const chapters = metas.chapters?.split(/\s+/);
      const content = $(tree).children(".mainmatter");
      const symbols = content
        .children("[data-tex]")
        .toArray()
        .map((n) => $(n).attr("data-tex")!.trim());
      const description = content.children("p").text();
      const target = metas.target;
      if (!target) throw Error("Missing target for " + key);
      const scope = (chapter: string, tex: string) => {
        if (key === "substitution") return !tex.includes("\\dashv");
        if (key === "weak") return tex.includes("\\wh");
        if (key === "step") return tex.includes("\\leadsto");
        return !chapters || chapters.includes(chapter);
      };
      return {
        key,
        title: title.split(" › ").at(-1)!,
        target,
        description,
        symbols,
        scope,
      };
    });
}

type Entry = ReturnType<typeof glossary>[number];
export function notation(
  render: (tex: string) => string,
  manifest: Parameters<typeof glossary>[0],
) {
  const entries = glossary(manifest);
  const patterns = new Map<string, Entry[]>();
  const byKey = new Map<string, Entry>();
  for (const entry of entries) {
    if (byKey.has(entry.key)) throw Error("Duplicate notation: " + entry.key);
    byKey.set(entry.key, entry);
    for (const symbol of entry.symbols.filter(Boolean)) {
      const fragment = render(symbol).match(
        /<semantics><mrow>(.*?)<\/mrow><annotation/s,
      )?.[1];
      if (!fragment) throw Error("Missing MathML for " + symbol);
      patterns.set(fragment, [...(patterns.get(fragment) ?? []), entry]);
    }
  }
  const alternatives = [...patterns.keys()].sort((a, b) => b.length - a.length);
  const matcher = new RegExp(
    alternatives.map((s) => s.replace(/[.*+?^$()|[\]{}\\]/g, "\\$&")).join("|"),
    "g",
  );
  function attributes(key: string | undefined) {
    if (!key) return "";
    const entry = byKey.get(key);
    if (!entry) throw Error("Unknown notation: " + key);
    const { title } = entry;
    return (
      ' data-term="' +
      key +
      '" role="link" tabindex="0" aria-label="' +
      title +
      '"'
    );
  }
  function annotate(
    html: string,
    chapter: string,
    tex: string,
    judgement: string | undefined,
  ) {
    return html.replace(matcher, (fragment) => {
      const candidates = patterns.get(fragment);
      if (!candidates) throw Error("Unknown fragment " + fragment);
      const matches = candidates.filter(({ scope }) => scope(chapter, tex));
      if (!matches.length) return fragment;
      if (matches.length > 1) throw Error("Ambiguous notation: " + tex);
      if (matches[0].key === judgement) return fragment;
      const attrs = attributes(matches[0].key);
      if (!/^<(msub|mover)\b/.test(fragment) && fragment.includes("><")) {
        return "<mrow" + attrs + ">" + fragment + "</mrow>";
      }
      return fragment.replace(/^<\w+/, (tag) => tag + attrs);
    });
  }
  function templates(
    labels: ReadonlyMap<string, string>,
    escape: (text: string) => string,
    href: (target: string) => string,
  ) {
    return entries
      .map(({ key, target, title, description }) => {
        const external = target.startsWith("https://");
        const label = external
          ? "Lean #" + target.split("/").at(-1)
          : labels.get(target);
        if (!label) throw Error("Missing notation target: " + target);
        return (
          '<template id="term-' +
          key +
          '"><strong>' +
          escape(title) +
          "</strong><div>" +
          escape(description) +
          '</div><a href="' +
          (external ? target : href(target)) +
          '">' +
          escape(label) +
          " ↗</a></template>"
        );
      })
      .join("");
  }
  return { annotate, attributes, templates };
}
