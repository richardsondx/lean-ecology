import Init

/-!
# Ecology, floor

This file states the first definitions for this field.
A claim in this field can be stated in Lean only after these definitions exist.
This file uses Lean core only. Every proof in this file is complete.
-/

namespace Ecology.Floor

inductive InteractionSign where
  | benefits | harms | neutral
  deriving DecidableEq, Repr

/-- The sign factor of an interaction: benefits is plus one, harms is minus one, neutral is zero. -/
def InteractionSign.factor : InteractionSign -> Int
  | .benefits => 1
  | .harms => -1
  | .neutral => 0

/-- A population state, stored as a whole number of individuals. -/
structure Population where
  individuals : Nat
  deriving DecidableEq, Repr

/-- One birth adds one individual. -/
def Population.oneBirth (p : Population) : Population :=
  { individuals := p.individuals + 1 }

theorem oneBirth_adds_one (p : Population) : (p.oneBirth).individuals = p.individuals + 1 := rfl

end Ecology.Floor
