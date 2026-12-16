/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

@[expose] public section

namespace Metalean

open Lean (Name)

inductive Reject where
  | parse
  | unboundVariable
  | unknownName (name : Name)
  | unknownLevelParam
  | duplicateLevelParam
  | duplicateName
  | arity
  | shape
  | positivity
  | eqShape
  | nonPropTheorem
  | illTyped
  | invalidInductive
  | notSort
  | notForall
  | notDefEq
  | recursorLevel
  | fieldLevel
  | natSize
deriving DecidableEq, Inhabited, Repr

inductive Decline where
  | unreducedOccurrence
  | nested
  | «unsafe»
  | literal
  | unchecked
deriving DecidableEq, Inhabited, Repr

inductive Failure where
  | reject (r : Reject)
  | decline (d : Decline)
  | internal
deriving DecidableEq, Inhabited, Repr

instance : MonadLift (Except Failure) (EIO Failure) where
  monadLift
    | .ok a => pure a
    | .error f => throw f

end Metalean
