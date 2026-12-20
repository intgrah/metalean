/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

import Cli
import Metalean.Checker.Fast.Loader
import Metalean.Checker.Frontend.Safe.Loader
import Metalean.Checker.Frontend.Slow.Loader
import Metalean.Checker.NbE.Conversion
import Metalean.Checker.Safe.Infer

/-!
# Main
This is the entry point, as the name suggests
-/

open Metalean
open Cli

def options (p : Parsed) : Checker.Driver.Options where
  input := p.positionalArg! "input" |>.as! String
  verbose := p.hasFlag "verbose"
  jobs := p.flag? "jobs" |>.map (·.as! Nat) |>.getD 8

def runFast (p : Parsed) : IO UInt32 :=
  Checker.Driver.run (options p) (discard ∘ Checker.Fast.check)

def runVerified (method : Checker.Frontend.Safe.Method) (p : Parsed) : IO UInt32 :=
  Checker.Driver.run (options p) fun ds => do
    let mut st := Checker.Frontend.Safe.State.initial
    for d in ds do
      let start ← IO.monoNanosNow
      if d.isUnsafe then d.failed true true true
      st ← (Checker.Frontend.Safe.step method st d.decl).elim (d.failed true true true) pure
      ds.log d start

def runSafe := runVerified @Checker.Safe.syntaxEngine

def runNbE := runVerified @Checker.NbE.engine

def runSlow (p : Parsed) : IO UInt32 :=
  Checker.Driver.run (options p) fun ds => do
    let mut st := Checker.Frontend.Slow.State.initial
    for d in ds do
      let start ← IO.monoNanosNow
      let some next := Checker.Frontend.Slow.step st d.decl
        | d.failed false false false
      st := next
      ds.log d start

def fastCmd : Cmd := `[Cli|
  fast VIA runFast;
  "Check a lean4export NDJSON file with the fast checker."

  FLAGS:
    v, verbose; "Print scanning progress, then each declaration's number out of total, name and time
      taken to check it, as each check completes."
    j, jobs : Nat; "The number of worker threads checking declarations (default 8)."

  ARGS:
    input : String; "The NDJSON export to check."
]

def safeCmd : Cmd := `[Cli|
  safe VIA runSafe;
  "Check a lean4export NDJSON file with the safe checker."

  FLAGS:
    v, verbose; "Print scanning progress, then each declaration's number out of total, name and time
      taken to check it."

  ARGS:
    input : String; "The NDJSON export to check."
]

def nbeCmd : Cmd := `[Cli|
  nbe VIA runNbE;
  "Check a lean4export NDJSON file using normalisation by evaluation."

  FLAGS:
    v, verbose; "Print scanning progress, then each declaration's number out of total, name and time
      taken to check it."

  ARGS:
    input : String; "The NDJSON export to check."
]

def slowCmd : Cmd := `[Cli|
  slow VIA runSlow;
  "Check a lean4export NDJSON file with the slow checker."

  FLAGS:
    v, verbose; "Print scanning progress, then each declaration's number out of total, name and time
      taken to check it."

  ARGS:
    input : String; "The NDJSON export to check."
]

def mainCmd : Cmd := `[Cli|
  metalean NOOP;
  "Verified typechecker"

  SUBCOMMANDS:
    fastCmd;
    nbeCmd;
    safeCmd;
    slowCmd
]

public def main : List String → IO UInt32 :=
  mainCmd.validate
