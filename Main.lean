/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

import Cli
import Metalean.Checker.UnsafeFast.Loader
import Metalean.Checker.Frontend.Safe.Loader
import Metalean.Checker.Frontend.SafeFast.Loader
import Metalean.Checker.Frontend.Slow.Loader

open Cli
open Metalean.Checker
open Driver (Declarations DriverM)

def Cli.Parsed.options (p : Parsed) : Driver.Options where
  input := p.positionalArg! "input" |>.as! String
  verbose := p.hasFlag "verbose"
  jobs := p.flag? "jobs" |>.map (·.as! Nat) |>.getD 8

def checkerCmd {σ : Type} (name : String) (check : Declarations → DriverM σ)
    (description : String := name) (parallel : Bool := false) : Cmd :=
  let verbose := Cli.Flag.paramless (some "v") "verbose"
    "Print scanning progress and per-declaration timings."
  let jobs := Cli.Flag.mk (some "j") "jobs"
    "The number of worker threads checking declarations (default 8)." Nat
  Cmd.mk name none s!"Check a lean4export NDJSON file with the {description} checker."
    (flags := if parallel then #[verbose, jobs] else #[verbose])
    (positionalArgs := #[⟨"input", "The NDJSON export to check.", String⟩])
    (run := fun p => Driver.run p.options check)

def mainCmd : Cmd :=
  Cmd.mk "metalean" none "Verified typechecker" (run := fun _ => pure 0)
    (subCmds := #[
      checkerCmd "slow" Frontend.Slow.check,
      checkerCmd "safe" Frontend.Safe.check,
      checkerCmd "safefast" Frontend.SafeFast.check "safe fast" (parallel := true),
      checkerCmd "unsafefast" UnsafeFast.check "unsafe fast" (parallel := true)
    ])

public def main : List String → IO UInt32 :=
  mainCmd.validate
