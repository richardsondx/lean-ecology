import Init

/-!
# Ecology, core

This file states the main textbook results for the first population
problems on the coverage bench, in the order the coverage map lists them:

* Problem 2, exponential growth doubling.
* Problem 3, logistic growth limit.
* Problem 4, age structure and growth.

This file uses Lean core only. Every proof in this file is complete.
-/

namespace Ecology.Core

/-! ## Problem 2: Exponential growth doubling

Textbook rule: under exponential growth with a fixed doubling time, a
population doubles in every doubling period. After `k` doubling periods
a population that starts at `n0` individuals holds `n0 * 2 ^ k`
individuals. In particular one period doubles the population and two
periods multiply it by four.
-/

/-- Population after `k` doubling periods, starting from `n0`. -/
def expPop (n0 k : Nat) : Nat :=
  n0 * 2 ^ k

/-- Zero doubling periods leaves the population unchanged. -/
theorem expPop_zero (n0 : Nat) : expPop n0 0 = n0 := by
  simp [expPop]

/-- One doubling period doubles the population. -/
theorem expPop_one_doubling (n0 : Nat) : expPop n0 1 = 2 * n0 := by
  simp [expPop, Nat.mul_comm]

/-- Two doubling periods multiply the population by four. -/
theorem expPop_two_doublings (n0 : Nat) : expPop n0 2 = 4 * n0 := by
  simp [expPop]
  omega

/-- Each extra doubling period doubles the population again. -/
theorem expPop_step (n0 k : Nat) : expPop n0 (k + 1) = 2 * expPop n0 k := by
  show n0 * 2 ^ (k + 1) = 2 * (n0 * 2 ^ k)
  rw [Nat.pow_succ, ← Nat.mul_assoc]
  exact Nat.mul_comm _ _

/-- Concrete case: 50 individuals after 3 doubling periods are 400. -/
theorem expPop_example : expPop 50 3 = 400 := rfl

/-- Concrete case: 12 individuals after 1 doubling period are 24. -/
theorem expPop_example_one : expPop 12 1 = 24 := rfl

/-! ## Problem 3: Logistic growth limit

Textbook rule: logistic growth slows as a population approaches its
carrying capacity `K`. The population never grows past `K`, a population
already at `K` stays at `K`, and a population below `K` does not shrink.
The step used here is the standard bounded step in whole individuals:
each step closes half of the remaining gap to `K`, so the gap to `K`
never grows and the population stays at or below `K` at every step.
-/

/-- One logistic step toward carrying capacity `K`, from `N`. -/
def logisticStep (K N : Nat) : Nat :=
  N + (K - N) / 2

/-- A population at carrying capacity stays at carrying capacity. -/
theorem logisticStep_at_capacity (K : Nat) : logisticStep K K = K := by
  simp [logisticStep]

/-- A logistic step never takes a population above carrying capacity. -/
theorem logisticStep_le_capacity (K N : Nat) (h : N ≤ K) :
    logisticStep K N ≤ K := by
  unfold logisticStep
  have h1 : (K - N) / 2 ≤ K - N := Nat.div_le_self _ _
  have h2 : N + (K - N) = K := Nat.add_sub_cancel' h
  omega

/-- A logistic step never shrinks the population. -/
theorem logisticStep_ge_self (K N : Nat) : N ≤ logisticStep K N := by
  unfold logisticStep
  exact Nat.le_add_right _ _

/-- A logistic step never widens the gap to carrying capacity. -/
theorem logisticStep_gap_not_wider (K N : Nat) (h : N ≤ K) :
    K - logisticStep K N ≤ K - N := by
  have h1 : N ≤ logisticStep K N := logisticStep_ge_self K N
  omega

/-- Concrete case: with capacity 100, a population of 20 steps to 60. -/
theorem logisticStep_example : logisticStep 100 20 = 60 := rfl

/-- Concrete case: with capacity 100, a population of 60 steps to 80. -/
theorem logisticStep_example_two : logisticStep 100 60 = 80 := rfl

/-- Repeated logistic steps, `n` steps from `N` toward capacity `K`. -/
def logisticIter (K N : Nat) : Nat → Nat
  | 0 => N
  | n + 1 => logisticStep K (logisticIter K N n)

/-- After any number of logistic steps the population is still at or
below carrying capacity. This is the limit statement: logistic growth
from below capacity stays bounded by capacity forever. -/
theorem logisticIter_le_capacity (K N : Nat) (h : N ≤ K) :
    ∀ n : Nat, logisticIter K N n ≤ K := by
  intro n
  induction n with
  | zero => exact h
  | succ m ih => exact logisticStep_le_capacity K _ ih

/-- After any number of logistic steps the population has not shrunk
below where it started. -/
theorem logisticIter_ge_start (K N : Nat) :
    ∀ n : Nat, N ≤ logisticIter K N n := by
  intro n
  induction n with
  | zero => exact Nat.le_refl N
  | succ m ih =>
    have h1 : logisticIter K N m ≤ logisticIter K N (m + 1) :=
      logisticStep_ge_self K _
    omega

/-! ## Problem 4: Age structure and growth

Textbook rule: a population is split into age classes, the total
population is the sum of the classes, and next season's classes come
from this season's classes: the young class is born from the adults,
and the adult class gains the young that mature. Growth of the total
is set by this age structure, not by the total alone.
-/

/-- A two-class age structure: juveniles and adults. -/
structure AgeClasses where
  juveniles : Nat
  adults : Nat
  deriving DecidableEq, Repr

/-- The total population is the sum of the age classes. -/
def AgeClasses.total (s : AgeClasses) : Nat :=
  s.juveniles + s.adults

/-- One season of age-structured growth: each adult produces
`fertility` juveniles, every juvenile matures into an adult, and
every adult stays an adult. -/
def ageStep (fertility : Nat) (s : AgeClasses) : AgeClasses :=
  { juveniles := fertility * s.adults
    adults := s.juveniles + s.adults }

/-- The young class next season is fertility times this season's adults. -/
theorem ageStep_juveniles (fertility : Nat) (s : AgeClasses) :
    (ageStep fertility s).juveniles = fertility * s.adults := rfl

/-- The adult class next season is this season's juveniles plus adults. -/
theorem ageStep_adults (fertility : Nat) (s : AgeClasses) :
    (ageStep fertility s).adults = s.juveniles + s.adults := rfl

/-- The total next season, written out from the age structure. -/
theorem ageStep_total (fertility : Nat) (s : AgeClasses) :
    (ageStep fertility s).total =
      fertility * s.adults + (s.juveniles + s.adults) := rfl

/-- The adult class never shrinks under this growth step. -/
theorem ageStep_adults_ge (fertility : Nat) (s : AgeClasses) :
    s.adults ≤ (ageStep fertility s).adults := by
  rw [ageStep_adults]
  exact Nat.le_add_left _ _

/-- With zero fertility there are no juveniles next season. -/
theorem ageStep_zero_fertility (s : AgeClasses) :
    (ageStep 0 s).juveniles = 0 := by
  simp [ageStep]

/-- Concrete case: 10 juveniles and 30 adults total 40. -/
theorem ageClasses_total_example :
    (AgeClasses.mk 10 30).total = 40 := rfl

/-- Concrete case: fertility 2, 10 juveniles and 30 adults step to
60 juveniles and 40 adults, a total of 100. -/
theorem ageStep_example :
    (ageStep 2 (AgeClasses.mk 10 30)).total = 100 := rfl

/-- The total population of a list of age classes is the sum of the
class counts, so a population with more classes is counted class by
class. -/
def totalPopulation (classes : List Nat) : Nat :=
  classes.sum

/-- No age classes means a total population of zero. -/
theorem totalPopulation_nil : totalPopulation [] = 0 := rfl

/-- The total splits into the first age class plus the rest. -/
theorem totalPopulation_cons (c : Nat) (rest : List Nat) :
    totalPopulation (c :: rest) = c + totalPopulation rest := rfl

/-- Concrete case: age classes 10, 20 and 30 give a total of 60. -/
theorem totalPopulation_example : totalPopulation [10, 20, 30] = 60 := rfl

end Ecology.Core
