export type Macros = Record<string, string>;
type Term = { name: string; args: Term[] } | { children: Term[] };
export type Formula = { key: string | undefined; sides: Term[][] };
type Command = (name: string) => string;

const relations = new Map([
  ["\\typ", "type"],
  ["\\ok", "wellformed"],
  ["\\tele", "telescope"],
  ["\\pos", "fields"],
  ["\\env", "global"],
  ["\\ent", "entry"],
  ["\\inductive", "inductive"],
  ["\\wh", "weak"],
  ["\\leadsto", "step"],
  ["\\twoheadrightarrow", "head"],
  ["\\Downarrow", "normalises"],
  ["\\Vdash", "computable"],
]);

const validity = new Map([
  ["\\models_M", "valid"],
  ["\\models_{\\mathrm D}", "domain-valid"],
  ["\\models_{\\mathrm N}", "normalisation-valid"],
  ["\\models_{\\mathrm S}", "set-valid"],
]);

function judgement(terms: Term[], chapter: string) {
  const head = terms.findIndex(
    (t) =>
      "name" in t &&
      ["\\J", "\\at", "\\ext", "\\vdash", "\\Vdash", "\\models"].includes(
        t.name,
      ),
  );
  if (head < 0) return;
  const turnstile = terms[head];
  if ("name" in turnstile && turnstile.name === "\\models")
    return validity.get(typeset(terms.slice(head, head + 3)));
  const subject = terms.slice(head + 1);
  const equality = subject.some((t) => "name" in t && t.name === "\\equiv");
  if (chapter === "inductive-types") {
    const [first, second] = subject;
    if (first && "name" in first) {
      if (first.name === "F")
        return equality ? "eliminator-equality" : "eliminator-typing";
      if (first.name === "_" && second) {
        if ("children" in second) return "choices";
        if (second.name === "F" || second.name === "G") return "choice-typing";
      }
      const last = subject.at(-1);
      if (
        first.name === "\\ctor" &&
        last &&
        "name" in last &&
        last.name === "\\ok"
      )
        return "constructor-formation";
    }
    const [relation, target] = subject.slice(-2);
    if (
      relation &&
      "name" in relation &&
      relation.name === "\\dashv" &&
      target &&
      "name" in target &&
      target.name === "I"
    )
      return "arguments";
  }
  for (const t of terms) {
    if ("name" in t && t.name === "\\dashv")
      return equality ? "substitution-equality" : "wellformed-substitution";
    if ("name" in t && relations.has(t.name)) return relations.get(t.name);
  }
  return equality ? "equality" : "typing";
}

export function arity(value: string) {
  return Math.max(
    0,
    ...Array.from(value.matchAll(/#(\d)/g), (m) => Number(m[1])),
  );
}

export function grammar(macros: Macros) {
  const parameters = new Map(
    Object.entries(macros).map(([cmd, value]) => [cmd, arity(value)]),
  );
  parameters.set("\\mathsf", 1);
  return function parse(input: string, chapter: string): Formula {
    const tokens = input.match(/\\[a-zA-Z]+|\\.|[\s\S]/gu) ?? [];
    let pos = 0;
    function atom(): Term {
      const name = tokens[pos++];
      if (!name || name === "}") throw Error("Missing operand in " + input);
      if (name === "{") {
        const children = sequence();
        if (tokens[pos++] !== "}") throw Error("Unclosed group in " + input);
        return { children };
      }
      const args = [];
      for (let i = 0; i < (parameters.get(name) ?? 0); i++) {
        while (tokens[pos]?.trim() === "") pos++;
        args.push(atom());
      }
      return { name, args };
    }
    function sequence(): Term[] {
      const terms = [];
      while (pos < tokens.length && tokens[pos] !== "}") terms.push(atom());
      return terms;
    }
    const terms = sequence();
    if (pos !== tokens.length)
      throw Error("Unexpected closing brace in " + input);
    const key = judgement(
      terms.filter((t) => !("name" in t) || t.name.trim() !== ""),
      chapter,
    );
    const eq = terms.findIndex((t) => "name" in t && t.name === "\\equiv");
    return {
      key,
      sides: eq > 0 ? [terms.slice(0, eq), terms.slice(eq)] : [terms],
    };
  };
}

export function typeset(
  terms: Term[],
  command: Command = (name) => name,
): string {
  return terms
    .map((t) => {
      if ("children" in t) return "{" + typeset(t.children, command) + "}";
      const args = t.args.map((arg) =>
        "children" in arg
          ? typeset([arg], command)
          : "{" + typeset([arg], command) + "}",
      );
      return command(t.name) + args.join("");
    })
    .join("");
}

export function formulaText(formula: Formula, command?: Command) {
  return formula.sides.map((terms) => typeset(terms, command)).join("");
}
