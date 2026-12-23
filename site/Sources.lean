import Lean
import Metalean.Checker.UnsafeFast.Check
import Metalean.Checker.Frontend.Slow.Loader
import Metalean.SetSemantics.Consistency
import Metalean.SetTheory.ZFC.SmallSupport
import Metalean.Typing.ProofFields

open Lean

run_cmd do
  if let some path ← IO.getEnv "METALEAN_SOURCE_INDEX" then
    let env ← getEnv
    let mut index := #[]
    for mod in env.header.moduleNames, i in [:env.header.moduleNames.size] do
      if mod.getRoot == `Metalean then
        let entries := declRangeExt.getModuleEntries env i .server
        for (name, ranges) in entries do
          let decl := (privateToUserName name).toString
          let range := ranges.range
          index := index.push <| Json.mkObj [
            ("module", toJson mod.toString), ("decl", toJson decl),
            ("line", toJson ranges.selectionRange.pos.line),
            ("start", toJson range.pos.line), ("end", toJson range.endPos.line)]
    IO.FS.writeFile path (Json.arr index).compress
