/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

import Cli
import Metalean.Checker.Fast.Loader
import Metalean.Checker.Frontend.NbE.Loader
import Metalean.Checker.Frontend.Safe.Loader
import Metalean.Checker.Frontend.SafeFast.Loader
import Metalean.Checker.Frontend.Slow.Loader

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

def runSafeFast (p : Parsed) : IO UInt32 :=
  Checker.Driver.run (options p) (discard ∘ Checker.Frontend.SafeFast.check)

def runVerified {σ : Type} (initial : σ) (step : σ → Checker.EEntry → Option σ)
    (nat str bytes : Bool) (p : Parsed) : IO UInt32 :=
  Checker.Driver.run (options p) fun ds => do
    let mut st := initial
    for d in ds do
      let start ← IO.monoNanosNow
      let some next := step st d.decl | d.failed nat str bytes
      st := next
      ds.log d start

open Checker.Frontend

def runSafe := runVerified Intrinsic.State.initial Safe.step true true true

def runNbE := runVerified Intrinsic.State.initial NbE.step true true true

def runSlow := runVerified Slow.State.initial Slow.step false false false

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

def safeFastCmd : Cmd := `[Cli|
  safefast VIA runSafeFast;
  "Check a lean4export NDJSON file with the parallel verified checker."

  FLAGS:
    v, verbose; "Print scanning progress and per-declaration timings."
    j, jobs : Nat; "The number of worker threads checking declarations (default 8)."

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
    safeFastCmd;
    slowCmd
]

public def main : List String → IO UInt32 :=
  mainCmd.validate
