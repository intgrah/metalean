import { readFileSync, readdirSync, writeFileSync } from "node:fs";

const width = 88;
const indent = "  ";

function endGroup(text: string, start: number): number {
  const close = { "{": "}", "[": "]", "(": ")" }[text[start]];
  for (let i = start + 1; i < text.length; i++) {
    const c = text[i];
    if (c === close) return i + 1;
    if (c === "\\") i++;
    else if (c === "{" || c === text[start]) i = endGroup(text, i) - 1;
  }
  throw Error("Unclosed group: " + text.slice(start, start + 60));
}

function words(text: string) {
  const result: string[] = [];
  let start = 0;
  for (let i = 0; i < text.length; i++) {
    const c = text[i];
    if (c === "\\") i++;
    else if (c === "{") i = endGroup(text, i) - 1;
    else if (c === "[") {
      const end = endGroup(text, i);
      i = (text[end] === "(" ? endGroup(text, end) : end) - 1;
    } else if (/\s/.test(c)) {
      if (start < i) result.push(text.slice(start, i));
      start = i + 1;
    }
  }
  if (start < text.length) result.push(text.slice(start));
  return result;
}

function wrap(text: string, margin: string, prefix = "", suffix = "") {
  const tokens = words(text);
  if (!tokens.length) return margin + prefix + suffix;
  tokens[tokens.length - 1] += suffix;
  const lines = [margin + prefix + tokens[0]];
  for (const token of tokens.slice(1)) {
    const line = lines.length - 1;
    if ([...(lines[line] + " " + token)].length <= width)
      lines[line] += " " + token;
    else lines.push(margin + (prefix ? indent : "") + token);
  }
  return lines.join("\n");
}

function format(text: string) {
  const lines: string[] = [];
  let depth = 0;
  let pos = 0;
  while (pos < text.length) {
    const next = text.indexOf("\n", pos);
    const end = next < 0 ? text.length : next;
    const line = text.slice(pos, end).trim();
    const start = pos + text.slice(pos, end).indexOf(line);
    pos = end + 1;
    if (!line) {
      if (lines.length && lines.at(-1)) lines.push("");
      continue;
    }
    const margin = indent.repeat(depth);
    const prefix = line.match(/^\\(?:p|li)\{/)?.[0];
    if (prefix || line.startsWith("##{") || line.startsWith("\\note{")) {
      const open = text.indexOf("{", start);
      let stop = endGroup(text, open);
      if (prefix) {
        lines.push(wrap(text.slice(open + 1, stop - 1), margin, prefix, "}"));
      } else if (line.startsWith("\\note{")) {
        if (text[stop] !== "{") throw Error("Expected note body");
        const body = stop + 1;
        stop = endGroup(text, stop);
        lines.push(
          margin + text.slice(start, body),
          wrap(text.slice(body, stop - 1), margin + indent),
          margin + "}",
        );
      } else {
        lines.push(margin + text.slice(start, stop));
      }
      pos = stop;
      while (pos < text.length && /[ \t\r]/.test(text[pos])) pos++;
      if (pos < text.length && text[pos] !== "\n")
        throw Error("Unexpected text after " + line);
      pos++;
      continue;
    }
    lines.push(indent.repeat(depth - (line.startsWith("}") ? 1 : 0)) + line);
    for (let i = 0; i < line.length; i++) {
      if (line[i] === "\\") i++;
      else if (line[i] === "{") depth++;
      else if (line[i] === "}") depth--;
    }
  }
  if (depth !== 0) throw Error("Unbalanced braces");
  return lines.join("\n").trimEnd() + "\n";
}

const changes = new Map<string, string>();
for (const file of readdirSync("trees").filter((name) =>
  name.endsWith(".tree"),
)) {
  const path = "trees/" + file;
  const input = readFileSync(path, "utf8");
  try {
    const output = format(input);
    if (format(output) !== output) throw Error("Formatting is not idempotent");
    if (input.replace(/\s+/g, " ") !== output.replace(/\s+/g, " "))
      throw Error("Changed tokens");
    if (output !== input) changes.set(path, output);
  } catch (cause) {
    throw Error(path, { cause });
  }
}
for (const [path, text] of changes) writeFileSync(path, text);
