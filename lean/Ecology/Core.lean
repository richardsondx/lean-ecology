import Init

/-!
# Ecology, core

This file states the main textbook results for the first population
problems on the coverage bench, in the order the coverage map lists them:

* Problem 2, exponential growth doubling.
* Problem 3, logistic growth limit.
* Problem 4, age structure and growth.
* Problem 5, mark-recapture population estimate.
* Problem 6, metapopulation patch rescue.
* Problem 7, Allee effect threshold.
* Problem 8, life table survival curve.
* Problem 9, predator-prey cycles, Lotka-Volterra.
* Problem 10, competitive exclusion.
* Problem 11, mutualism benefit balance.
* Problem 12, parasite load effect.
* Problem 13, keystone species removal.
* Problem 14, apparent competition.
* Problem 15, pollination network links.
* Problem 16, trophic level energy share.
* Problem 17, food chain length limit.
* Problem 18, nutrient cycle residence time.
* Problem 19, primary production from light.
* Problem 20, decomposition rate factors.
* Problem 21, ecosystem respiration balance.
* Problem 22, top-down and bottom-up control.
* Problem 23, species richness count.
* Problem 24, Shannon diversity index.
* Problem 25, species-area curve.
* Problem 26, sampling effort and completeness.
* Problem 27, endemism share.
* Problem 28, evenness from shares.
* Problem 29, rarefaction curve form.
* Problem 30, habitat patch connectivity.
* Problem 31, edge effect depth.
* Problem 32, corridor use by animals.
* Problem 33, island biogeography balance.
* Problem 34, local adaptation gradient.
* Problem 35, phenology shift with warming.
* Problem 36, giving-up density in foraging.
* Problem 37, extinction risk from range size.
* Problem 38, minimum viable population.
* Problem 39, invasive spread speed.
* Problem 40, reserve design, one large or several small.
* Problem 43, wildlife disease spillover path.
* Problem 44, restoration success measure.
* Problem 45, species range shift poleward.
* Problem 46, ocean species depth shift.
* Problem 47, fire regime change.
* Problem 48, harvest quota from growth.
* Problem 49, rewilding trophic cascade.
* Problem 50, carbon stored in restored habitat.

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

/-! ## Problem 5: Mark-recapture population estimate

Textbook rule (Lincoln-Petersen): mark `M` individuals and release them.
Later catch a second sample of `C` individuals, of which `R` carry the
mark. If the marked share in the second sample matches the marked share
in the whole population, the population estimate is `M * C / R`: the
recaptured share `R / C` estimates the marked share `M / N`, so solving
for `N` gives `N = M * C / R`.
-/

/-- The Lincoln-Petersen mark-recapture population estimate: `M`
marked, a second sample of `C`, of which `R` are recaptured marked. -/
def lincolnEstimate (marked second recaptured : Nat) : Nat :=
  marked * second / recaptured

/-- When the recapture count divides the product exactly, the estimate
times the recapture count recovers the product exactly: the estimate
really does solve `R * N = M * C`. -/
theorem lincolnEstimate_mul_recaptured (marked second recaptured : Nat)
    (h : recaptured ∣ marked * second) :
    lincolnEstimate marked second recaptured * recaptured =
      marked * second :=
  Nat.div_mul_cancel h

/-- The same recovery, with the recapture count on the left. -/
theorem recaptured_mul_lincolnEstimate (marked second recaptured : Nat)
    (h : recaptured ∣ marked * second) :
    recaptured * lincolnEstimate marked second recaptured =
      marked * second := by
  rw [Nat.mul_comm]
  exact lincolnEstimate_mul_recaptured marked second recaptured h

/-- If every individual in the second sample is a recapture, the
estimate is exactly the number marked: the whole population was marked. -/
theorem lincolnEstimate_all_recaptured (marked second : Nat)
    (h : 0 < second) : lincolnEstimate marked second second = marked := by
  unfold lincolnEstimate
  exact Nat.mul_div_cancel marked h

/-- With no recaptures the Nat estimate is zero: the method gives no
usable estimate, which is the recorded degenerate case. -/
theorem lincolnEstimate_zero_recaptured (marked second : Nat) :
    lincolnEstimate marked second 0 = 0 := by
  simp [lincolnEstimate]

/-- Concrete case: 50 marked, a second sample of 40 with 10 recaptures
gives an estimate of 200. -/
theorem lincolnEstimate_example : lincolnEstimate 50 40 10 = 200 := rfl

/-- Concrete case: 30 marked, a second sample of 20 with 5 recaptures
gives an estimate of 120. -/
theorem lincolnEstimate_example_two : lincolnEstimate 30 20 5 = 120 := rfl

/-! ## Problem 6: Metapopulation patch rescue

Textbook rule: a metapopulation occupies some of its habitat patches.
Empty patches can be recolonised by migrants from occupied patches, and
this rescue effect raises the number of occupied patches, but occupancy
can never pass the total number of patches and never falls from rescue
alone. One rescue step adds the recolonised patches, capped at the
total number of patches.
-/

/-- One rescue step: `occupied` of `total` patches are occupied, and
`rescued` empty patches are recolonised, capped at the total. -/
def rescueStep (total occupied rescued : Nat) : Nat :=
  min total (occupied + rescued)

/-- Occupancy after a rescue step never passes the total patch count. -/
theorem rescueStep_le_total (total occupied rescued : Nat) :
    rescueStep total occupied rescued ≤ total :=
  Nat.min_le_left _ _

/-- A rescue step never lowers occupancy, provided occupancy started
at or below the total patch count. -/
theorem rescueStep_ge_occupied (total occupied rescued : Nat)
    (h : occupied ≤ total) : occupied ≤ rescueStep total occupied rescued := by
  unfold rescueStep
  omega

/-- If the rescued patches cover every empty patch, the rescue step
fills the whole metapopulation. -/
theorem rescueStep_full (total occupied rescued : Nat)
    (h : total ≤ occupied + rescued) :
    rescueStep total occupied rescued = total := by
  unfold rescueStep
  omega

/-- With no rescued patches, occupancy is unchanged. -/
theorem rescueStep_no_rescue (total occupied : Nat) (h : occupied ≤ total) :
    rescueStep total occupied 0 = occupied := by
  unfold rescueStep
  omega

/-- Concrete case: 3 of 10 patches occupied, 4 rescued, gives 7. -/
theorem rescueStep_example : rescueStep 10 3 4 = 7 := rfl

/-- Concrete case: rescue is capped, 3 of 10 occupied with 20 rescued
gives the full 10, not 23. -/
theorem rescueStep_example_cap : rescueStep 10 3 20 = 10 := rfl

/-! ## Problem 7: Allee effect threshold

Textbook rule: below a threshold population size `A`, the Allee effect
makes a population decline (individuals are too sparse to find mates or
defend themselves), while above the threshold the population grows.
The threshold is an unstable dividing point: the side of the threshold
a population starts on decides whether it falls or rises. The step
recorded here halves a population at or below the threshold and adds
one to a population above it.
-/

/-- One Allee step with threshold `A`: at or below the threshold the
population halves, above the threshold it grows by one. -/
def alleeStep (A N : Nat) : Nat :=
  if N ≤ A then N / 2 else N + 1

/-- At or below the threshold, the step is the halving rule. -/
theorem alleeStep_of_le (A N : Nat) (h : N ≤ A) :
    alleeStep A N = N / 2 := by
  unfold alleeStep
  rw [if_pos h]

/-- At or below the threshold, a positive population strictly falls:
this is the decline side of the Allee effect. -/
theorem alleeStep_lt_of_le (A N : Nat) (h0 : 0 < N) (h : N ≤ A) :
    alleeStep A N < N := by
  rw [alleeStep_of_le A N h]
  exact Nat.div_lt_self h0 (by omega)

/-- Above the threshold, the step is the growth rule. -/
theorem alleeStep_of_gt (A N : Nat) (h : A < N) :
    alleeStep A N = N + 1 := by
  unfold alleeStep
  rw [if_neg (by omega)]

/-- Above the threshold, the population strictly grows: this is the
growth side of the Allee effect. -/
theorem alleeStep_gt_of_gt (A N : Nat) (h : A < N) :
    N < alleeStep A N := by
  rw [alleeStep_of_gt A N h]
  omega

/-- An empty population stays empty under the Allee step. -/
theorem alleeStep_zero (A : Nat) : alleeStep A 0 = 0 := by
  unfold alleeStep
  simp

/-- Concrete case: threshold 10, a population of 8 halves to 4. -/
theorem alleeStep_example_below : alleeStep 10 8 = 4 := rfl

/-- Concrete case: threshold 10, a population of 20 grows to 21. -/
theorem alleeStep_example_above : alleeStep 10 20 = 21 := rfl

/-! ## Problem 8: Life table survival curve

Textbook rule: a life table follows a cohort through age classes. Each
class loses the individuals that die in it, so the survivor counts form
a non-increasing curve that starts at the cohort size and never goes
negative or rises. The survival curve is the list of survivor counts,
one per age class, starting with the full cohort.
-/

/-- Survivors after one age class in which `died` individuals die. -/
def lifeStep (alive died : Nat) : Nat :=
  alive - died

/-- One life table step never raises the survivor count. -/
theorem lifeStep_le (alive died : Nat) : lifeStep alive died ≤ alive :=
  Nat.sub_le _ _

/-- If no more die than are alive, the survivors are exactly the
starting count minus the deaths. -/
theorem lifeStep_eq (alive died : Nat) (h : died ≤ alive) :
    lifeStep alive died + died = alive := by
  unfold lifeStep
  exact Nat.sub_add_cancel h

/-- The survival curve: survivor counts for a cohort of `start`
individuals facing the per-class death counts `deaths`, starting with
the full cohort and then one count per age class. -/
def survivalCurve (start : Nat) : List Nat → List Nat
  | [] => [start]
  | d :: ds => start :: survivalCurve (start - d) ds

/-- The survival curve always starts at the full cohort size. -/
theorem survivalCurve_head (start : Nat) (deaths : List Nat) :
    (survivalCurve start deaths).head? = some start := by
  cases deaths with
  | nil => rfl
  | cons d ds => rfl

/-- The curve has one more entry than there are age classes: the
starting count plus one survivor count per class. -/
theorem survivalCurve_length (start : Nat) :
    ∀ deaths : List Nat,
      (survivalCurve start deaths).length = deaths.length + 1 := by
  intro deaths
  induction deaths generalizing start with
  | nil => rfl
  | cons d ds ih => simp [survivalCurve, ih]

/-- Every count on the survival curve is at or below the cohort size:
the curve never rises, the defining shape of a survival curve. -/
theorem survivalCurve_all_le (start : Nat) :
    ∀ (deaths : List Nat) (x : Nat), x ∈ survivalCurve start deaths →
      x ≤ start := by
  intro deaths
  induction deaths generalizing start with
  | nil =>
    intro x hx
    simp [survivalCurve] at hx
    omega
  | cons d ds ih =>
    intro x hx
    simp [survivalCurve] at hx
    rcases hx with rfl | hx
    · exact Nat.le_refl _
    · have h1 : x ≤ start - d := ih _ x hx
      omega

/-- Concrete case: a cohort of 100 with deaths 10, 20 and 30 has the
survival curve 100, 90, 70, 40. -/
theorem survivalCurve_example :
    survivalCurve 100 [10, 20, 30] = [100, 90, 70, 40] := rfl

/-- Concrete case: with no deaths the curve stays at the cohort size. -/
theorem survivalCurve_example_no_deaths :
    survivalCurve 50 [0, 0] = [50, 50, 50] := rfl

/-! ## Problem 9: Predator-prey cycles, Lotka-Volterra

Textbook rule: in the Lotka-Volterra cycle, prey grow by births and are
removed by predation, and predators grow by eating prey and are removed
by deaths. Predation rises with the number of predators, prey fall as
predation rises, and predators then fall for lack of prey: that lag is
the cycle. The discrete step recorded here counts the prey eaten in one
period as the predators times the catch per predator, capped at the
prey present, then updates each population by its gains and losses.
-/

/-- Prey eaten in one period: `predators` predators each catching
`perPredator` prey, capped at the `prey` present. -/
def predation (predators perPredator prey : Nat) : Nat :=
  min prey (predators * perPredator)

/-- Predation never exceeds the prey present. -/
theorem predation_le_prey (predators perPredator prey : Nat) :
    predation predators perPredator prey ≤ prey :=
  Nat.min_le_left _ _

/-- Predation never exceeds what the predators can catch. -/
theorem predation_le_catch (predators perPredator prey : Nat) :
    predation predators perPredator prey ≤ predators * perPredator :=
  Nat.min_le_right _ _

/-- When the predators can catch at most the prey present, predation is
exactly the catch. -/
theorem predation_eq_catch (predators perPredator prey : Nat)
    (h : predators * perPredator ≤ prey) :
    predation predators perPredator prey = predators * perPredator := by
  unfold predation
  omega

/-- With no predators there is no predation. -/
theorem predation_no_predators (perPredator prey : Nat) :
    predation 0 perPredator prey = 0 := by
  simp [predation]

/-- Prey after one Lotka-Volterra period: prey plus births, minus the
prey eaten. -/
def lvPreyNext (prey predators births perPredator : Nat) : Nat :=
  prey + births - predation predators perPredator prey

/-- The prey eaten plus the prey left is exactly prey plus births: the
step only moves prey between the eaten and the surviving counts. -/
theorem lvPreyNext_add_predation (prey predators births perPredator : Nat) :
    lvPreyNext prey predators births perPredator +
      predation predators perPredator prey = prey + births := by
  have h1 : predation predators perPredator prey ≤ prey :=
    predation_le_prey predators perPredator prey
  unfold lvPreyNext
  omega

/-- Prey after one period never exceed prey plus births. -/
theorem lvPreyNext_le (prey predators births perPredator : Nat) :
    lvPreyNext prey predators births perPredator ≤ prey + births := by
  unfold lvPreyNext
  exact Nat.sub_le _ _

/-- With no predators, prey simply gain their births. -/
theorem lvPreyNext_no_predators (prey births perPredator : Nat) :
    lvPreyNext prey 0 births perPredator = prey + births := by
  unfold lvPreyNext
  simp [predation]

/-- Predators after one period: predators plus one new predator per
`conversion` prey eaten, minus predator deaths. The gain is recorded
with the eaten count and the conversion divisor as inputs. -/
def lvPredNext (predators eaten deaths : Nat) : Nat :=
  predators + eaten - deaths

/-- Predators after one period never exceed predators plus the gain
from prey eaten. -/
theorem lvPredNext_le (predators eaten deaths : Nat) :
    lvPredNext predators eaten deaths ≤ predators + eaten := by
  unfold lvPredNext
  exact Nat.sub_le _ _

/-- When deaths do not exceed predators plus the gain, the deaths plus
the predators left recover predators plus the gain exactly. -/
theorem lvPredNext_add_deaths (predators eaten deaths : Nat)
    (h : deaths ≤ predators + eaten) :
    lvPredNext predators eaten deaths + deaths = predators + eaten := by
  unfold lvPredNext
  omega

/-- Concrete case: 5 predators catching 4 prey each from 100 prey eat
20 prey. -/
theorem predation_example : predation 5 4 100 = 20 := rfl

/-- Concrete case: 100 prey, 20 births and 20 eaten leave 100 prey. -/
theorem lvPreyNext_example : lvPreyNext 100 5 20 4 = 100 := rfl

/-- Concrete case: 5 predators gaining 20 and losing 3 leave 22. -/
theorem lvPredNext_example : lvPredNext 5 20 3 = 22 := rfl

/-! ## Problem 10: Competitive exclusion

Textbook rule: two species competing for the same resource cannot
coexist at parity forever: the stronger competitor in a period grows
while the weaker one declines, so the weaker is eventually excluded.
The step recorded here compares the two counts: the larger (or equal
first) species grows by one and the smaller halves.
-/

/-- One competitive exclusion step on counts `a` and `b`: the species
that is not smaller grows by one, the smaller one halves. -/
def exclusionStep (a b : Nat) : Nat × Nat :=
  if b ≤ a then (a + 1, b / 2) else (a / 2, b + 1)

/-- When `b` is at or below `a`, the step follows the first rule. -/
theorem exclusionStep_of_ge (a b : Nat) (h : b ≤ a) :
    exclusionStep a b = (a + 1, b / 2) := by
  unfold exclusionStep
  rw [if_pos h]

/-- When `a` is below `b`, the step follows the second rule. -/
theorem exclusionStep_of_lt (a b : Nat) (h : a < b) :
    exclusionStep a b = (a / 2, b + 1) := by
  unfold exclusionStep
  rw [if_neg (by omega)]

/-- When `b` is at or below `a`, the leading species strictly grows. -/
theorem exclusionStep_fst_gt_of_ge (a b : Nat) (h : b ≤ a) :
    a < (exclusionStep a b).1 := by
  rw [exclusionStep_of_ge a b h]
  omega

/-- When `b` is at or below `a` and positive, the trailing species
strictly falls: the exclusion side of the rule. -/
theorem exclusionStep_snd_lt_of_ge (a b : Nat) (h0 : 0 < b) (h : b ≤ a) :
    (exclusionStep a b).2 < b := by
  rw [exclusionStep_of_ge a b h]
  exact Nat.div_lt_self h0 (by omega)

/-- Equal counts follow the first rule: the first species edges ahead. -/
theorem exclusionStep_eq (a : Nat) :
    exclusionStep a a = (a + 1, a / 2) :=
  exclusionStep_of_ge a a (Nat.le_refl a)

/-- Concrete case: 20 against 8 steps to 21 against 4. -/
theorem exclusionStep_example : exclusionStep 20 8 = (21, 4) := rfl

/-- Concrete case: 6 against 20 steps to 3 against 21. -/
theorem exclusionStep_example_two : exclusionStep 6 20 = (3, 21) := rfl

/-! ## Problem 11: Mutualism benefit balance

Textbook rule: in a mutualism each species gains from the presence of
the other, so each population grows by a benefit proportional to its
partner's size, and neither is harmed. The balance is positive on both
sides: with a positive partner and a positive benefit rate, both
species strictly grow, and with no partner there is no benefit.
-/

/-- One mutualism step on counts `a` and `b`: `a` gains `gainA` per
individual of `b`, and `b` gains `gainB` per individual of `a`. -/
def mutualStep (a b gainA gainB : Nat) : Nat × Nat :=
  (a + gainA * b, b + gainB * a)

/-- The first species after the step, written out. -/
theorem mutualStep_fst (a b gainA gainB : Nat) :
    (mutualStep a b gainA gainB).1 = a + gainA * b := rfl

/-- The second species after the step, written out. -/
theorem mutualStep_snd (a b gainA gainB : Nat) :
    (mutualStep a b gainA gainB).2 = b + gainB * a := rfl

/-- Mutualism never shrinks the first species. -/
theorem mutualStep_fst_ge (a b gainA gainB : Nat) :
    a ≤ (mutualStep a b gainA gainB).1 := by
  rw [mutualStep_fst]
  exact Nat.le_add_right _ _

/-- Mutualism never shrinks the second species. -/
theorem mutualStep_snd_ge (a b gainA gainB : Nat) :
    b ≤ (mutualStep a b gainA gainB).2 := by
  rw [mutualStep_snd]
  exact Nat.le_add_right _ _

/-- With a positive partner and a positive benefit rate, the first
species strictly grows: the benefit side of the balance. -/
theorem mutualStep_fst_gt (a b gainA gainB : Nat)
    (hb : 0 < b) (hg : 0 < gainA) :
    a < (mutualStep a b gainA gainB).1 := by
  rw [mutualStep_fst]
  have h1 : 0 < gainA * b := Nat.mul_pos hg hb
  omega

/-- With no partner, the first species gains nothing. -/
theorem mutualStep_fst_no_partner (a gainA gainB : Nat) :
    (mutualStep a 0 gainA gainB).1 = a := by
  simp [mutualStep]

/-- Concrete case: 10 and 20 with unit gains step to 30 and 30. -/
theorem mutualStep_example : mutualStep 10 20 1 1 = (30, 30) := rfl

/-- Concrete case: 5 and 4 with gains 2 and 3 step to 13 and 19. -/
theorem mutualStep_example_two : mutualStep 5 4 2 3 = (13, 19) := rfl

/-! ## Problem 12: Parasite load effect

Textbook rule: parasites remove hosts in proportion to the parasite
load: each parasite accounts for a fixed number of host losses, up to
the whole host population. A heavier load never leaves more hosts, no
parasites means no loss, and a load at or above the host count removes
every host.
-/

/-- Host losses from a parasite load: `parasites` parasites each
accounting for `perParasite` host losses, capped at the hosts present. -/
def parasiteLoss (hosts parasites perParasite : Nat) : Nat :=
  min hosts (parasites * perParasite)

/-- Parasite losses never exceed the hosts present. -/
theorem parasiteLoss_le_hosts (hosts parasites perParasite : Nat) :
    parasiteLoss hosts parasites perParasite ≤ hosts :=
  Nat.min_le_left _ _

/-- Hosts left after the parasite load has acted. -/
def hostAfterParasites (hosts parasites perParasite : Nat) : Nat :=
  hosts - parasiteLoss hosts parasites perParasite

/-- The hosts left plus the losses recover the hosts exactly: the load
only moves hosts between the surviving and the lost counts. -/
theorem hostAfterParasites_add_loss (hosts parasites perParasite : Nat) :
    hostAfterParasites hosts parasites perParasite +
      parasiteLoss hosts parasites perParasite = hosts := by
  have h1 : parasiteLoss hosts parasites perParasite ≤ hosts :=
    parasiteLoss_le_hosts hosts parasites perParasite
  unfold hostAfterParasites
  omega

/-- Parasites never raise the host count. -/
theorem hostAfterParasites_le (hosts parasites perParasite : Nat) :
    hostAfterParasites hosts parasites perParasite ≤ hosts := by
  unfold hostAfterParasites
  exact Nat.sub_le _ _

/-- With no parasites, no hosts are lost. -/
theorem hostAfterParasites_no_parasites (hosts perParasite : Nat) :
    hostAfterParasites hosts 0 perParasite = hosts := by
  simp [hostAfterParasites, parasiteLoss]

/-- A load at or above the host count removes every host. -/
theorem hostAfterParasites_heavy (hosts parasites perParasite : Nat)
    (h : hosts ≤ parasites * perParasite) :
    hostAfterParasites hosts parasites perParasite = 0 := by
  have h1 : parasiteLoss hosts parasites perParasite = hosts := by
    unfold parasiteLoss
    omega
  unfold hostAfterParasites
  rw [h1]
  exact Nat.sub_self _

/-- Concrete case: 10 parasites at 3 losses each remove 30 of 100
hosts, leaving 70. -/
theorem hostAfterParasites_example :
    hostAfterParasites 100 10 3 = 70 := rfl

/-- Concrete case: 50 parasites at 3 losses each remove all 100 hosts. -/
theorem hostAfterParasites_example_heavy :
    hostAfterParasites 100 50 3 = 0 := rfl

/-! ## Problem 13: Keystone species removal

Textbook rule: a keystone species has an effect on its community far
larger than its own abundance suggests. Removing it removes not only
the keystone species itself but also the species that depend on it
alone, so the community loses more species than the one removed, and
it never gains species from a removal.
-/

/-- Species lost when a keystone species is removed: the keystone
itself plus the `dependents` species that rely on it alone. -/
def keystoneLoss (dependents : Nat) : Nat :=
  dependents + 1

/-- A keystone removal always loses at least the keystone itself. -/
theorem keystoneLoss_pos (dependents : Nat) : 0 < keystoneLoss dependents := by
  unfold keystoneLoss
  omega

/-- Species left in a community of `total` species after its keystone
species, with `dependents` dependent species, is removed. -/
def afterKeystoneRemoval (total dependents : Nat) : Nat :=
  total - keystoneLoss dependents

/-- A keystone removal never raises the species count. -/
theorem afterKeystoneRemoval_le (total dependents : Nat) :
    afterKeystoneRemoval total dependents ≤ total := by
  unfold afterKeystoneRemoval
  exact Nat.sub_le _ _

/-- The species left plus the species lost recover the community
exactly, when the loss does not exceed the community: the removal
only moves species between the surviving and the lost counts. -/
theorem afterKeystoneRemoval_add_loss (total dependents : Nat)
    (h : keystoneLoss dependents ≤ total) :
    afterKeystoneRemoval total dependents + keystoneLoss dependents =
      total := by
  unfold afterKeystoneRemoval
  exact Nat.sub_add_cancel h

/-- When the loss fits in the community, the removal strictly lowers
the species count: the keystone effect is a real loss, not a shuffle. -/
theorem afterKeystoneRemoval_lt (total dependents : Nat)
    (h : keystoneLoss dependents ≤ total) :
    afterKeystoneRemoval total dependents < total := by
  have h1 : 0 < keystoneLoss dependents := keystoneLoss_pos dependents
  unfold afterKeystoneRemoval
  omega

/-- With no dependent species, a removal loses exactly the keystone
itself: the count falls by one. -/
theorem afterKeystoneRemoval_no_dependents (total : Nat) :
    afterKeystoneRemoval total 0 = total - 1 := rfl

/-- Concrete case: removing a keystone with 4 dependent species from
a community of 20 species leaves 15 species. -/
theorem afterKeystoneRemoval_example :
    afterKeystoneRemoval 20 4 = 15 := rfl

/-- Concrete case: a keystone with 4 dependent species accounts for a
loss of 5 species, more than the one species removed. -/
theorem keystoneLoss_example : keystoneLoss 4 = 5 := rfl

/-! ## Problem 14: Apparent competition

Textbook rule: two prey species that share a predator compete
indirectly. More of the first prey supports more predators, and the
extra predators eat more of the second prey, so the second prey falls
even though the two prey never meet and share no food. With no first
prey there is no boost to the predators and no indirect harm.
-/

/-- Predators supported when the first prey is present: the base
predator count plus `gain` extra predators per individual of the
first prey. -/
def apparentPredators (basePredators preyA gain : Nat) : Nat :=
  basePredators + gain * preyA

/-- The first prey never lowers the predator count. -/
theorem apparentPredators_ge (basePredators preyA gain : Nat) :
    basePredators ≤ apparentPredators basePredators preyA gain := by
  unfold apparentPredators
  exact Nat.le_add_right _ _

/-- With no first prey, the predator count is unchanged: no indirect
effect without the shared prey. -/
theorem apparentPredators_no_preyA (basePredators gain : Nat) :
    apparentPredators basePredators 0 gain = basePredators := by
  simp [apparentPredators]

/-- Second prey lost to apparent competition: the extra predators
from the first prey, each taking `perPredator` of the second prey,
capped at the second prey present. -/
def apparentPreyBLoss (preyB preyA gain perPredator : Nat) : Nat :=
  min preyB (gain * preyA * perPredator)

/-- Apparent competition never removes more of the second prey than
are present. -/
theorem apparentPreyBLoss_le (preyB preyA gain perPredator : Nat) :
    apparentPreyBLoss preyB preyA gain perPredator ≤ preyB :=
  Nat.min_le_left _ _

/-- Second prey left after apparent competition has acted. -/
def apparentPreyBAfter (preyB preyA gain perPredator : Nat) : Nat :=
  preyB - apparentPreyBLoss preyB preyA gain perPredator

/-- The second prey left plus the losses recover the second prey
exactly: apparent competition only moves the second prey between the
surviving and the lost counts. -/
theorem apparentPreyBAfter_add_loss (preyB preyA gain perPredator : Nat) :
    apparentPreyBAfter preyB preyA gain perPredator +
      apparentPreyBLoss preyB preyA gain perPredator = preyB := by
  have h1 : apparentPreyBLoss preyB preyA gain perPredator ≤ preyB :=
    apparentPreyBLoss_le preyB preyA gain perPredator
  unfold apparentPreyBAfter
  omega

/-- With no first prey, the second prey is unharmed: the indirect
competition vanishes. -/
theorem apparentPreyBAfter_no_preyA (preyB gain perPredator : Nat) :
    apparentPreyBAfter preyB 0 gain perPredator = preyB := by
  simp [apparentPreyBAfter, apparentPreyBLoss]

/-- Concrete case: 10 base predators with a gain of 2 per first prey
and 30 first prey support 70 predators. -/
theorem apparentPredators_example : apparentPredators 10 30 2 = 70 := rfl

/-- Concrete case: 100 second prey, 30 first prey at a gain of 2 and
1 loss per extra predator leave 40 second prey. -/
theorem apparentPreyBAfter_example :
    apparentPreyBAfter 100 30 2 1 = 40 := rfl

/-! ## Problem 15: Pollination network links

Textbook rule: a pollination network links plants to the pollinators
that visit them. With `p` plant species and `q` pollinator species
there are `p * q` possible links, the total realised links are the
sum of the per-plant link counts, and the realised links can never
pass the possible links when each plant links to each pollinator at
most once.
-/

/-- Possible links in a pollination network: every plant species
could in principle link to every pollinator species. -/
def possibleLinks (plants pollinators : Nat) : Nat :=
  plants * pollinators

/-- With no plant species there are no possible links. -/
theorem possibleLinks_zero_plants (pollinators : Nat) :
    possibleLinks 0 pollinators = 0 := by
  simp [possibleLinks]

/-- The possible links are symmetric in plants and pollinators: the
network is bipartite, so swapping the two sides changes nothing. -/
theorem possibleLinks_comm (plants pollinators : Nat) :
    possibleLinks plants pollinators = possibleLinks pollinators plants := by
  unfold possibleLinks
  exact Nat.mul_comm _ _

/-- Concrete case: 3 plant species and 4 pollinator species allow 12
possible links. -/
theorem possibleLinks_example : possibleLinks 3 4 = 12 := rfl

/-- The realised links of a pollination network: the sum of the
per-plant link counts, one count per plant species. -/
def pollinationLinks (counts : List Nat) : Nat :=
  counts.sum

/-- No plant species means no realised links. -/
theorem pollinationLinks_nil : pollinationLinks [] = 0 := rfl

/-- The realised links split into the first plant's links plus the
links of the remaining plants. -/
theorem pollinationLinks_cons (c : Nat) (rest : List Nat) :
    pollinationLinks (c :: rest) = c + pollinationLinks rest := rfl

/-- Concrete case: per-plant link counts 3, 0 and 5 give 8 realised
links in total. -/
theorem pollinationLinks_example : pollinationLinks [3, 0, 5] = 8 := rfl

/-! ## Problem 16: Trophic level energy share

Textbook rule: energy falls steeply up a food chain. Under the ten
percent law, only about a tenth of the energy at one trophic level
reaches the next level, the rest is lost as heat, waste and work. So
energy never rises from one level to the next, a positive level
strictly loses energy, and repeated steps shrink the share further.
-/

/-- Energy reaching the next trophic level: a tenth of the energy at
this level, in whole energy units. -/
def trophicNext (energy : Nat) : Nat :=
  energy / 10

/-- A trophic step never raises the energy. -/
theorem trophicNext_le (energy : Nat) : trophicNext energy ≤ energy :=
  Nat.div_le_self _ _

/-- A positive energy strictly falls at the next trophic level: the
loss side of the ten percent law. -/
theorem trophicNext_lt (energy : Nat) (h0 : 0 < energy) :
    trophicNext energy < energy := by
  unfold trophicNext
  exact Nat.div_lt_self h0 (by omega)

/-- Energy lost in one trophic step. -/
def trophicLoss (energy : Nat) : Nat :=
  energy - trophicNext energy

/-- The energy reaching the next level plus the energy lost recover
the energy exactly: the step only splits energy between the share
passed on and the share lost. -/
theorem trophicNext_add_loss (energy : Nat) :
    trophicNext energy + trophicLoss energy = energy := by
  have h1 : trophicNext energy ≤ energy := trophicNext_le energy
  unfold trophicLoss
  omega

/-- Energy after `levels` trophic steps from `energy`. -/
def trophicLevel (energy : Nat) : Nat → Nat
  | 0 => energy
  | n + 1 => trophicNext (trophicLevel energy n)

/-- Zero trophic steps leave the energy unchanged. -/
theorem trophicLevel_zero (energy : Nat) : trophicLevel energy 0 = energy :=
  rfl

/-- After any number of trophic steps the energy is at or below the
starting energy: the share only ever shrinks up the food chain. -/
theorem trophicLevel_le (energy : Nat) :
    ∀ n : Nat, trophicLevel energy n ≤ energy := by
  intro n
  induction n with
  | zero => exact Nat.le_refl energy
  | succ m ih =>
    have h1 : trophicLevel energy (m + 1) =
        trophicNext (trophicLevel energy m) := rfl
    rw [h1]
    have h2 : trophicNext (trophicLevel energy m) ≤ trophicLevel energy m :=
      trophicNext_le _
    omega

/-- Concrete case: 1000 energy units pass 100 units to the next
trophic level. -/
theorem trophicNext_example : trophicNext 1000 = 100 := rfl

/-- Concrete case: 10000 energy units leave 100 units after two
trophic steps, a hundredth of the start. -/
theorem trophicLevel_example : trophicLevel 10000 2 = 100 := rfl

/-! ## Problem 17: Food chain length limit

Textbook rule: a food chain cannot run forever. Each link passes on
only about a tenth of the energy it receives, so the energy left falls
at every link, and once the starting energy is below the amount a
further link needs, the chain stops: a start below ten units supports
no further link at all, and a start below a thousand units is gone
after three links. Chain length is limited by starting energy.
-/

/-- Energy left after `n` links of a food chain that starts with
`energy` units, each link passing on a tenth of what it receives. -/
def chainEnergy (energy : Nat) : Nat → Nat
  | 0 => energy
  | n + 1 => chainEnergy energy n / 10

/-- Zero links leave the starting energy unchanged. -/
theorem chainEnergy_zero (energy : Nat) : chainEnergy energy 0 = energy :=
  rfl

/-- After any number of links the energy is at or below the starting
energy: a chain never gains energy along its length. -/
theorem chainEnergy_le (energy : Nat) :
    ∀ n : Nat, chainEnergy energy n ≤ energy := by
  intro n
  induction n with
  | zero => exact Nat.le_refl energy
  | succ m ih =>
    have h1 : chainEnergy energy (m + 1) = chainEnergy energy m / 10 := rfl
    rw [h1]
    have h2 : chainEnergy energy m / 10 ≤ chainEnergy energy m :=
      Nat.div_le_self _ _
    omega

/-- A start below ten units supports no further link: after one link
no energy is left, so the chain has length zero beyond its base. -/
theorem chainEnergy_one_eq_zero_of_lt (energy : Nat) (h : energy < 10) :
    chainEnergy energy 1 = 0 := by
  have h1 : chainEnergy energy 1 = energy / 10 := rfl
  rw [h1]
  omega

/-- A start below a thousand units is gone after three links: the
chain length is at most three for such a start. -/
theorem chainEnergy_three_eq_zero_of_lt (energy : Nat) (h : energy < 1000) :
    chainEnergy energy 3 = 0 := by
  have h1 : chainEnergy energy 3 = energy / 10 / 10 / 10 := rfl
  rw [h1]
  omega

/-- Concrete case: 10000 energy units leave 1000 after one link and
10 after three links. -/
theorem chainEnergy_example : chainEnergy 10000 1 = 1000 := rfl

/-- Concrete case: 10000 energy units leave 10 after three links. -/
theorem chainEnergy_example_three : chainEnergy 10000 3 = 10 := rfl

/-- Concrete case: 500 energy units leave nothing after three links,
so a chain starting at 500 has at most three links. -/
theorem chainEnergy_example_limit : chainEnergy 500 3 = 0 := rfl

/-! ## Problem 18: Nutrient cycle residence time

Textbook rule: the residence time of a nutrient in a pool is the size
of the pool divided by the rate at which the nutrient leaves the pool.
A bigger pool holds the nutrient longer, a pool with no nutrient has
residence time zero, and the residence time times the outflow rate
never passes the pool size, recovering it exactly when the outflow
divides the pool evenly.
-/

/-- Residence time of a nutrient: a pool of `stock` units losing
`outflow` units per time step stays in the pool for
`stock / outflow` time steps. -/
def residenceTime (stock outflow : Nat) : Nat :=
  stock / outflow

/-- The residence time times the outflow rate never passes the pool
size: the nutrient counted as resident never exceeds the pool. -/
theorem residenceTime_mul_outflow_le (stock outflow : Nat) :
    residenceTime stock outflow * outflow ≤ stock :=
  Nat.div_mul_le_self _ _

/-- When the outflow divides the pool evenly, the residence time times
the outflow rate recovers the pool exactly: the residence time really
does solve `time * outflow = stock`. -/
theorem residenceTime_mul_outflow (stock outflow : Nat)
    (h : outflow ∣ stock) :
    residenceTime stock outflow * outflow = stock :=
  Nat.div_mul_cancel h

/-- An empty pool has residence time zero, whatever the outflow. -/
theorem residenceTime_zero_stock (outflow : Nat) :
    residenceTime 0 outflow = 0 := by
  simp [residenceTime]

/-- The residence time never passes the pool size when the outflow is
at least one unit per step. -/
theorem residenceTime_le_stock (stock outflow : Nat) (h : 0 < outflow) :
    residenceTime stock outflow ≤ stock := by
  unfold residenceTime
  exact Nat.div_le_self _ _

/-- Concrete case: a pool of 1000 units losing 20 units per step has
a residence time of 50 steps. -/
theorem residenceTime_example : residenceTime 1000 20 = 50 := rfl

/-- Concrete case: a pool of 300 units losing 10 units per step has
a residence time of 30 steps. -/
theorem residenceTime_example_two : residenceTime 300 10 = 30 := rfl

/-! ## Problem 19: Primary production from light

Textbook rule: primary production is set by the light plants receive.
Each unit of light is converted at a fixed rate into new plant matter,
so production rises with light, no light means no production, and
doubling the light doubles the production at the same rate.
-/

/-- Primary production from light: `light` units of light converted
at `perLight` units of new plant matter per unit of light. -/
def primaryProduction (light perLight : Nat) : Nat :=
  light * perLight

/-- With no light there is no primary production. -/
theorem primaryProduction_zero_light (perLight : Nat) :
    primaryProduction 0 perLight = 0 := by
  simp [primaryProduction]

/-- With a conversion rate of zero there is no primary production,
however much light there is. -/
theorem primaryProduction_zero_rate (light : Nat) :
    primaryProduction light 0 = 0 := by
  simp [primaryProduction]

/-- More light never lowers production at the same rate: production
is monotone in light. -/
theorem primaryProduction_mono_light (light₁ light₂ perLight : Nat)
    (h : light₁ ≤ light₂) :
    primaryProduction light₁ perLight ≤ primaryProduction light₂ perLight := by
  unfold primaryProduction
  exact Nat.mul_le_mul_right perLight h

/-- Doubling the light doubles the production at the same rate. -/
theorem primaryProduction_double_light (light perLight : Nat) :
    primaryProduction (2 * light) perLight =
      2 * primaryProduction light perLight := by
  unfold primaryProduction
  exact Nat.mul_assoc 2 light perLight

/-- With positive light and a positive rate, production is positive:
light really does make new plant matter. -/
theorem primaryProduction_pos (light perLight : Nat)
    (hl : 0 < light) (hr : 0 < perLight) :
    0 < primaryProduction light perLight := by
  unfold primaryProduction
  exact Nat.mul_pos hl hr

/-- Concrete case: 100 units of light at 3 units of production per
unit of light give 300 units of production. -/
theorem primaryProduction_example : primaryProduction 100 3 = 300 := rfl

/-- Concrete case: 40 units of light at 2 units of production per
unit of light give 80 units of production. -/
theorem primaryProduction_example_two : primaryProduction 40 2 = 80 := rfl

/-! ## Problem 20: Decomposition rate factors

Textbook rule: decomposition is faster when it is warmer and wetter.
The amount of litter broken down in a period is set by the temperature
factor times the moisture factor times a base rate, capped at the
litter present. A zero temperature or moisture factor stops
decomposition, and a heavy enough rate breaks down all the litter.
-/

/-- Litter broken down in one period: the temperature factor times
the moisture factor times the base rate `perFactor`, capped at the
`litter` present. -/
def decompLoss (litter tempFactor moistureFactor perFactor : Nat) : Nat :=
  min litter (tempFactor * moistureFactor * perFactor)

/-- Decomposition never breaks down more litter than is present. -/
theorem decompLoss_le (litter tempFactor moistureFactor perFactor : Nat) :
    decompLoss litter tempFactor moistureFactor perFactor ≤ litter :=
  Nat.min_le_left _ _

/-- Litter left after one period of decomposition. -/
def litterAfterDecomp (litter tempFactor moistureFactor perFactor : Nat) :
    Nat :=
  litter - decompLoss litter tempFactor moistureFactor perFactor

/-- The litter left plus the litter broken down recover the litter
exactly: decomposition only moves litter between the remaining and
the broken down counts. -/
theorem litterAfterDecomp_add_loss
    (litter tempFactor moistureFactor perFactor : Nat) :
    litterAfterDecomp litter tempFactor moistureFactor perFactor +
      decompLoss litter tempFactor moistureFactor perFactor = litter := by
  have h1 : decompLoss litter tempFactor moistureFactor perFactor ≤ litter :=
    decompLoss_le litter tempFactor moistureFactor perFactor
  unfold litterAfterDecomp
  omega

/-- Decomposition never raises the litter count. -/
theorem litterAfterDecomp_le
    (litter tempFactor moistureFactor perFactor : Nat) :
    litterAfterDecomp litter tempFactor moistureFactor perFactor ≤
      litter := by
  unfold litterAfterDecomp
  exact Nat.sub_le _ _

/-- A zero temperature factor stops decomposition: no litter is lost. -/
theorem litterAfterDecomp_zero_temp (litter moistureFactor perFactor : Nat) :
    litterAfterDecomp litter 0 moistureFactor perFactor = litter := by
  simp [litterAfterDecomp, decompLoss]

/-- A zero moisture factor stops decomposition: no litter is lost. -/
theorem litterAfterDecomp_zero_moisture
    (litter tempFactor perFactor : Nat) :
    litterAfterDecomp litter tempFactor 0 perFactor = litter := by
  simp [litterAfterDecomp, decompLoss]

/-- When the factor rate reaches the whole litter, all of it is
broken down in one period. -/
theorem litterAfterDecomp_heavy
    (litter tempFactor moistureFactor perFactor : Nat)
    (h : litter ≤ tempFactor * moistureFactor * perFactor) :
    litterAfterDecomp litter tempFactor moistureFactor perFactor = 0 := by
  have h1 : decompLoss litter tempFactor moistureFactor perFactor =
      litter := by
    unfold decompLoss
    omega
  unfold litterAfterDecomp
  rw [h1]
  exact Nat.sub_self _

/-- Concrete case: temperature factor 2, moisture factor 3 and a base
rate of 5 break down 30 of 100 units of litter, leaving 70. -/
theorem litterAfterDecomp_example :
    litterAfterDecomp 100 2 3 5 = 70 := rfl

/-- Concrete case: temperature factor 10, moisture factor 10 and a
base rate of 5 break down all 100 units of litter. -/
theorem litterAfterDecomp_example_heavy :
    litterAfterDecomp 100 10 10 5 = 0 := rfl

/-! ## Problem 21: Ecosystem respiration balance

Textbook rule: an ecosystem takes in carbon through gross primary
production and loses carbon through respiration. Total ecosystem
respiration is autotrophic respiration by plants plus heterotrophic
respiration by animals and microbes. Net ecosystem production is
gross primary production minus total respiration: the ecosystem gains
carbon exactly when production passes respiration, and the net plus
the respiration recover the gross production exactly.
-/

/-- Total ecosystem respiration: autotrophic respiration plus
heterotrophic respiration. -/
def totalRespiration (autotrophic heterotrophic : Nat) : Nat :=
  autotrophic + heterotrophic

/-- Total respiration, written out as the sum of its two parts. -/
theorem totalRespiration_eq (autotrophic heterotrophic : Nat) :
    totalRespiration autotrophic heterotrophic =
      autotrophic + heterotrophic := rfl

/-- Net ecosystem production: gross primary production minus total
respiration, in whole carbon units. -/
def netEcosystemProduction (gpp autotrophic heterotrophic : Nat) : Nat :=
  gpp - totalRespiration autotrophic heterotrophic

/-- Net ecosystem production never passes gross primary production. -/
theorem netEcosystemProduction_le (gpp autotrophic heterotrophic : Nat) :
    netEcosystemProduction gpp autotrophic heterotrophic ≤ gpp := by
  unfold netEcosystemProduction
  exact Nat.sub_le _ _

/-- When total respiration does not pass gross primary production,
the net production plus the total respiration recover the gross
production exactly: production splits into net gain and respiration. -/
theorem netEcosystemProduction_add_respiration
    (gpp autotrophic heterotrophic : Nat)
    (h : totalRespiration autotrophic heterotrophic ≤ gpp) :
    netEcosystemProduction gpp autotrophic heterotrophic +
      totalRespiration autotrophic heterotrophic = gpp := by
  unfold netEcosystemProduction
  exact Nat.sub_add_cancel h

/-- With no respiration at all, net production is the whole gross
production. -/
theorem netEcosystemProduction_no_respiration (gpp : Nat) :
    netEcosystemProduction gpp 0 0 = gpp := by
  simp [netEcosystemProduction, totalRespiration]

/-- When respiration reaches gross production, net production is
zero: the ecosystem balance is exactly even. -/
theorem netEcosystemProduction_balanced
    (gpp autotrophic heterotrophic : Nat)
    (h : gpp ≤ totalRespiration autotrophic heterotrophic) :
    netEcosystemProduction gpp autotrophic heterotrophic = 0 := by
  unfold netEcosystemProduction
  omega

/-- Concrete case: gross production 1000, autotrophic respiration
300 and heterotrophic respiration 200 give total respiration 500. -/
theorem totalRespiration_example : totalRespiration 300 200 = 500 := rfl

/-- Concrete case: gross production 1000 with respiration 300 and
200 leaves a net ecosystem production of 500. -/
theorem netEcosystemProduction_example :
    netEcosystemProduction 1000 300 200 = 500 := rfl

/-- Concrete case: gross production 400 with respiration 300 and
200 gives net production zero, respiration passes production. -/
theorem netEcosystemProduction_example_sink :
    netEcosystemProduction 400 300 200 = 0 := rfl

/-! ## Problem 22: Top-down and bottom-up control

Textbook rule: plant biomass in a food web is controlled from two
directions at once. Bottom-up control: more nutrients support more
plant growth, so plants gain in proportion to the nutrient supply.
Top-down control: more herbivores eat more plants, so plants lose in
proportion to the herbivore count, up to the plants present after the
nutrient gain. Either force alone moves the plants its own way, and
together they set the balance.
-/

/-- Bottom-up gain: `nutrients` units of nutrient, each supporting
`perNutrient` units of new plant growth. -/
def bottomUpGain (nutrients perNutrient : Nat) : Nat :=
  nutrients * perNutrient

/-- Top-down loss: `herbivores` herbivores each eating `perHerbivore`
plants, capped at the `plants` present. -/
def topDownLoss (plants herbivores perHerbivore : Nat) : Nat :=
  min plants (herbivores * perHerbivore)

/-- Top-down losses never exceed the plants present. -/
theorem topDownLoss_le (plants herbivores perHerbivore : Nat) :
    topDownLoss plants herbivores perHerbivore ≤ plants :=
  Nat.min_le_left _ _

/-- Plants after both controls act: plants plus the bottom-up
nutrient gain, minus the top-down herbivore loss counted against
that larger total. -/
def plantAfterControl (plants nutrients perNutrient herbivores
    perHerbivore : Nat) : Nat :=
  plants + bottomUpGain nutrients perNutrient -
    topDownLoss (plants + bottomUpGain nutrients perNutrient)
      herbivores perHerbivore

/-- The plants left plus the top-down loss recover the plants plus
the bottom-up gain exactly: top-down control only moves plants
between the surviving and the eaten counts. -/
theorem plantAfterControl_add_loss (plants nutrients perNutrient
    herbivores perHerbivore : Nat) :
    plantAfterControl plants nutrients perNutrient herbivores
        perHerbivore +
      topDownLoss (plants + bottomUpGain nutrients perNutrient)
        herbivores perHerbivore =
      plants + bottomUpGain nutrients perNutrient := by
  have h1 : topDownLoss (plants + bottomUpGain nutrients perNutrient)
      herbivores perHerbivore ≤
      plants + bottomUpGain nutrients perNutrient :=
    topDownLoss_le _ _ _
  unfold plantAfterControl
  omega

/-- Plants after both controls never pass plants plus the bottom-up
gain: top-down control never adds plants. -/
theorem plantAfterControl_le (plants nutrients perNutrient herbivores
    perHerbivore : Nat) :
    plantAfterControl plants nutrients perNutrient herbivores
        perHerbivore ≤
      plants + bottomUpGain nutrients perNutrient := by
  unfold plantAfterControl
  exact Nat.sub_le _ _

/-- With no herbivores there is no top-down loss, so the plants keep
the full bottom-up gain: bottom-up control alone. -/
theorem plantAfterControl_no_herbivores (plants nutrients perNutrient
    perHerbivore : Nat) :
    plantAfterControl plants nutrients perNutrient 0 perHerbivore =
      plants + bottomUpGain nutrients perNutrient := by
  simp [plantAfterControl, topDownLoss, bottomUpGain]

/-- With no nutrients there is no bottom-up gain, so the plants only
face the top-down loss: top-down control alone. -/
theorem plantAfterControl_no_nutrients (plants herbivores
    perHerbivore perNutrient : Nat) :
    plantAfterControl plants 0 perNutrient herbivores perHerbivore =
      plants - topDownLoss plants herbivores perHerbivore := by
  simp [plantAfterControl, bottomUpGain]

/-- Concrete case: 10 nutrients at 5 growth each give a bottom-up
gain of 50. -/
theorem bottomUpGain_example : bottomUpGain 10 5 = 50 := rfl

/-- Concrete case: 100 plants, a bottom-up gain of 50, and 10
herbivores eating 3 each leave 120 plants. -/
theorem plantAfterControl_example :
    plantAfterControl 100 10 5 10 3 = 120 := rfl

/-- Concrete case: 100 plants with no nutrients and 10 herbivores
eating 3 each leave 70 plants, top-down control alone. -/
theorem plantAfterControl_example_top_down :
    plantAfterControl 100 0 5 10 3 = 70 := rfl

/-! ## Problem 23: Species richness count

Textbook rule: species richness is the number of species present in
a sample or a community. A species counts once when at least one
individual of it is found, and it does not count when none are found,
however many individuals the other species have. Richness never
passes the number of species looked for, and a sample with every
species present has richness equal to that number.
-/

/-- Species richness of a sample: the count of species whose
individual count is positive, one entry per species looked for. -/
def richness : List Nat → Nat
  | [] => 0
  | c :: cs => (if 0 < c then 1 else 0) + richness cs

/-- No species looked for means a richness of zero. -/
theorem richness_nil : richness [] = 0 := rfl

/-- A species with no individuals adds nothing to the richness. -/
theorem richness_zero_cons (cs : List Nat) :
    richness (0 :: cs) = richness cs := by
  simp [richness]

/-- A species with individuals present adds exactly one to the
richness, however many individuals it has. -/
theorem richness_pos_cons (c : Nat) (cs : List Nat) (h : 0 < c) :
    richness (c :: cs) = 1 + richness cs := by
  simp [richness, h]

/-- Richness never passes the number of species looked for. -/
theorem richness_le_length : ∀ cs : List Nat, richness cs ≤ cs.length := by
  intro cs
  induction cs with
  | nil => exact Nat.zero_le _
  | cons c cs ih =>
    unfold richness
    by_cases h : 0 < c
    · rw [if_pos h]
      simp only [List.length_cons]
      omega
    · rw [if_neg h]
      simp only [List.length_cons]
      omega

/-- A single species that is present has richness one. -/
theorem richness_singleton_pos (c : Nat) (h : 0 < c) :
    richness [c] = 1 := by
  simp [richness, h]

/-- Concrete case: counts 10, 0, 5 and 3 have richness 3, the zero
count species is not present. -/
theorem richness_example : richness [10, 0, 5, 3] = 3 := rfl

/-- Concrete case: counts 0, 0 and 0 have richness 0, no species is
present. -/
theorem richness_example_none : richness [0, 0, 0] = 0 := rfl

/-- Concrete case: counts 4, 7 and 1 have richness 3, every species
looked for is present. -/
theorem richness_example_all : richness [4, 7, 1] = 3 := rfl

/-! ## Problem 24: Shannon diversity index

Textbook rule: the Shannon diversity index combines richness and
evenness. It is zero when only one species is present, it rises when
individuals are spread over more species, and it is largest for a
given total when the individuals are spread evenly. In integer form
the index is recorded scaled by the total count: with total `N` and
species counts `c`, the scaled index is `N * log2 N` minus the sum
over species of `c * log2 c`, with `log2` the whole number log base
two. One species gives zero, and an even split gives a positive
scaled index that grows with the number of species.
-/

/-- Whole number log base two, computed by repeated halving with a
fuel equal to the input, which always suffices. -/
def log2Fuel : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n < 2 then 0 else 1 + log2Fuel fuel (n / 2)

/-- Whole number log base two of `n`: the number of times `n` can be
halved before it falls below two. -/
def log2Floor (n : Nat) : Nat :=
  log2Fuel n n

/-- The log of zero is zero. -/
theorem log2Floor_zero : log2Floor 0 = 0 := rfl

/-- The log of one is zero. -/
theorem log2Floor_one : log2Floor 1 = 0 := rfl

/-- Concrete case: the log base two of 8 is 3. -/
theorem log2Floor_example : log2Floor 8 = 3 := rfl

/-- Concrete case: the log base two of 10 is 3. -/
theorem log2Floor_example_ten : log2Floor 10 = 3 := rfl

/-- The Shannon diversity index scaled by the total count: the
total times its log, minus the sum over species of each count times
its log, all in whole units. -/
def shannonScaled (counts : List Nat) : Nat :=
  counts.sum * log2Floor counts.sum -
    (counts.map (fun c => c * log2Floor c)).sum

/-- No species means a scaled Shannon index of zero. -/
theorem shannonScaled_nil : shannonScaled [] = 0 := rfl

/-- One species alone gives a scaled Shannon index of zero: there
is no diversity in a single species community, however many
individuals it has. -/
theorem shannonScaled_singleton (n : Nat) : shannonScaled [n] = 0 := by
  simp [shannonScaled]

/-- The scaled Shannon index never passes the total times its log:
the subtracted species terms never add to the index. -/
theorem shannonScaled_le (counts : List Nat) :
    shannonScaled counts ≤ counts.sum * log2Floor counts.sum := by
  unfold shannonScaled
  exact Nat.sub_le _ _

/-- Concrete case: two species of 10 individuals each have a scaled
Shannon index of 20, positive because the individuals are spread
over two species. -/
theorem shannonScaled_example : shannonScaled [10, 10] = 20 := rfl

/-- Concrete case: one species of 100 individuals has a scaled
Shannon index of 0. -/
theorem shannonScaled_example_single : shannonScaled [100] = 0 := rfl

/-- Concrete case: four species of 5 individuals each have a scaled
Shannon index of 40, larger than the two species case at the same
total of 20, because the individuals are spread over more species. -/
theorem shannonScaled_example_four : shannonScaled [5, 5, 5, 5] = 40 := rfl

/-! ## Problem 25: Species-area curve

Textbook rule: the number of species found grows with the area
sampled. The species-area curve is a power law: the species count is
a constant for the habitat times the area raised to a fixed exponent,
`S = c * A ^ z`. A larger area never holds fewer species on the
curve, no habitat constant means no species, and an exponent of zero
gives the constant itself, independent of area.
-/

/-- Species count on the species-area curve: a habitat constant
`coef` times `area` raised to the exponent `exponent`. -/
def speciesArea (coef area exponent : Nat) : Nat :=
  coef * area ^ exponent

/-- With no habitat constant there are no species, at any area. -/
theorem speciesArea_zero_coef (area exponent : Nat) :
    speciesArea 0 area exponent = 0 := by
  simp [speciesArea]

/-- With no area and a positive exponent there are no species: the
curve starts at the origin. -/
theorem speciesArea_zero_area (coef exponent : Nat) (h : 0 < exponent) :
    speciesArea coef 0 exponent = 0 := by
  simp [speciesArea, Nat.zero_pow h]

/-- An exponent of zero gives the habitat constant itself: the count
does not depend on area at all. -/
theorem speciesArea_zero_exponent (coef area : Nat) :
    speciesArea coef area 0 = coef := by
  simp [speciesArea]

/-- An exponent of one gives the constant times the area. -/
theorem speciesArea_one_exponent (coef area : Nat) :
    speciesArea coef area 1 = coef * area := by
  simp [speciesArea]

/-- A larger area never holds fewer species on the curve, at the
same constant and exponent: the curve is monotone in area. -/
theorem speciesArea_mono_area (coef area₁ area₂ exponent : Nat)
    (h : area₁ ≤ area₂) :
    speciesArea coef area₁ exponent ≤ speciesArea coef area₂ exponent := by
  unfold speciesArea
  exact Nat.mul_le_mul_left coef (Nat.pow_le_pow_left h exponent)

/-- With a positive constant, a positive area and any exponent, the
curve gives a positive species count. -/
theorem speciesArea_pos (coef area exponent : Nat)
    (hc : 0 < coef) (ha : 0 < area) :
    0 < speciesArea coef area exponent := by
  unfold speciesArea
  exact Nat.mul_pos hc (Nat.pow_pos ha)

/-- Concrete case: constant 2, area 10 and exponent 2 give 200
species on the curve. -/
theorem speciesArea_example : speciesArea 2 10 2 = 200 := rfl

/-- Concrete case: constant 3, area 4 and exponent 2 give 48
species on the curve. -/
theorem speciesArea_example_two : speciesArea 3 4 2 = 48 := rfl

/-! ## Problem 26: Sampling effort and completeness

Textbook rule: sampling finds more species as effort grows, up to
the species pool that is really there. Each survey adds the new
species it finds to the running total, capped at the pool. Sampling
completeness is the share of the pool found so far, in percent: it
is zero before any species are found, 100 exactly when the whole
pool has been found, and it never passes 100.
-/

/-- Species found after one more survey: the running total `found`
plus the `newFound` species this survey adds, capped at the pool
`pool` of species that are really there. -/
def foundAfterSurvey (pool found newFound : Nat) : Nat :=
  min pool (found + newFound)

/-- Sampling never finds more species than the pool holds. -/
theorem foundAfterSurvey_le_pool (pool found newFound : Nat) :
    foundAfterSurvey pool found newFound ≤ pool :=
  Nat.min_le_left _ _

/-- A survey never lowers the running total, provided the total
started at or below the pool. -/
theorem foundAfterSurvey_ge_found (pool found newFound : Nat)
    (h : found ≤ pool) : found ≤ foundAfterSurvey pool found newFound := by
  unfold foundAfterSurvey
  omega

/-- If a survey finds every species still missing, the running
total reaches the whole pool: sampling is complete. -/
theorem foundAfterSurvey_full (pool found newFound : Nat)
    (h : pool ≤ found + newFound) :
    foundAfterSurvey pool found newFound = pool := by
  unfold foundAfterSurvey
  omega

/-- A survey that finds nothing new leaves the total unchanged. -/
theorem foundAfterSurvey_no_new (pool found : Nat) (h : found ≤ pool) :
    foundAfterSurvey pool found 0 = found := by
  unfold foundAfterSurvey
  omega

/-- Sampling completeness in percent: the species `found` out of
the pool `pool`, as a percent, capped at 100. -/
def completenessPercent (found pool : Nat) : Nat :=
  min 100 (found * 100 / pool)

/-- Completeness never passes 100 percent. -/
theorem completenessPercent_le (found pool : Nat) :
    completenessPercent found pool ≤ 100 :=
  Nat.min_le_left _ _

/-- Before any species are found, completeness is zero. -/
theorem completenessPercent_zero_found (pool : Nat) :
    completenessPercent 0 pool = 0 := by
  simp [completenessPercent]

/-- When the whole pool has been found, completeness is exactly
100 percent. -/
theorem completenessPercent_complete (pool : Nat) (h : 0 < pool) :
    completenessPercent pool pool = 100 := by
  unfold completenessPercent
  rw [Nat.mul_comm pool 100, Nat.mul_div_cancel 100 h]
  exact Nat.min_self 100

/-- Concrete case: one survey finds 12 of a pool of 50, then a
second finds 20 more, giving 32 found in total. -/
theorem foundAfterSurvey_example : foundAfterSurvey 50 12 20 = 32 := rfl

/-- Concrete case: surveys are capped at the pool, 12 found plus
50 new in a pool of 50 gives the full 50, not 62. -/
theorem foundAfterSurvey_example_cap : foundAfterSurvey 50 12 50 = 50 := rfl

/-- Concrete case: 45 species found out of a pool of 50 is a
completeness of 90 percent. -/
theorem completenessPercent_example : completenessPercent 45 50 = 90 := rfl

/-- Concrete case: 30 species found out of a pool of 40 is a
completeness of 75 percent. -/
theorem completenessPercent_example_two :
    completenessPercent 30 40 = 75 := rfl

/-! ## Problem 27: Endemism share

Textbook rule: some species in a region are endemic, found nowhere
else, and the rest are shared with other regions. The endemism
share is the endemic species as a percent of all species in the
region: it is zero when no species is endemic, 100 exactly when
every species is endemic, and it never passes 100. The endemic and
the shared counts together recover the regional total.
-/

/-- Species in a region that are not endemic: the regional total
minus the endemic species, which are shared with other regions. -/
def nonEndemic (total endemic : Nat) : Nat :=
  total - endemic

/-- The endemic species plus the shared species recover the
regional total exactly, when the endemic count fits in the total. -/
theorem endemic_add_nonEndemic (total endemic : Nat)
    (h : endemic ≤ total) :
    endemic + nonEndemic total endemic = total := by
  unfold nonEndemic
  omega

/-- The shared species never pass the regional total. -/
theorem nonEndemic_le (total endemic : Nat) :
    nonEndemic total endemic ≤ total := by
  unfold nonEndemic
  exact Nat.sub_le _ _

/-- Endemism share in percent: the `endemic` species out of the
regional `total`, as a percent, capped at 100. -/
def endemicPercent (endemic total : Nat) : Nat :=
  min 100 (endemic * 100 / total)

/-- The endemism share never passes 100 percent. -/
theorem endemicPercent_le (endemic total : Nat) :
    endemicPercent endemic total ≤ 100 :=
  Nat.min_le_left _ _

/-- With no endemic species, the endemism share is zero. -/
theorem endemicPercent_zero_endemic (total : Nat) :
    endemicPercent 0 total = 0 := by
  simp [endemicPercent]

/-- When every species in the region is endemic, the endemism
share is exactly 100 percent. -/
theorem endemicPercent_all_endemic (total : Nat) (h : 0 < total) :
    endemicPercent total total = 100 := by
  unfold endemicPercent
  rw [Nat.mul_comm total 100, Nat.mul_div_cancel 100 h]
  exact Nat.min_self 100

/-- Concrete case: a region of 40 species with 12 endemic has 28
shared species. -/
theorem nonEndemic_example : nonEndemic 40 12 = 28 := rfl

/-- Concrete case: 12 endemic species out of a regional total of
40 is an endemism share of 30 percent. -/
theorem endemicPercent_example : endemicPercent 12 40 = 30 := rfl

/-- Concrete case: 25 endemic species out of a regional total of
50 is an endemism share of 50 percent. -/
theorem endemicPercent_example_two : endemicPercent 25 50 = 50 := rfl

/-! ## Problem 28: Evenness from shares

Textbook rule: evenness measures how evenly individuals are spread
across species, separate from how many species there are. Pielou's
evenness is the Shannon index divided by its largest possible
value for the species present, the log of the richness. It is 100
percent when the individuals are spread perfectly evenly, it falls
as one species comes to dominate, and a single species has no
spread at all, so its evenness here is zero. The percent below is
capped at 100, which the whole number logs can otherwise pass by a
little on uneven counts.
-/

/-- The largest scaled Shannon index a sample could have: its
total times the log of its richness, the spread being perfectly
even. -/
def maxShannonScaled (counts : List Nat) : Nat :=
  counts.sum * log2Floor (richness counts)

/-- Evenness in percent: the scaled Shannon index as a percent of
its largest possible value for the species present, capped at
100 percent. -/
def evennessPercent (counts : List Nat) : Nat :=
  min 100 (shannonScaled counts * 100 / maxShannonScaled counts)

/-- Evenness never passes 100 percent. -/
theorem evennessPercent_le (counts : List Nat) :
    evennessPercent counts ≤ 100 :=
  Nat.min_le_left _ _

/-- No species means an evenness of zero. -/
theorem evennessPercent_nil : evennessPercent [] = 0 := rfl

/-- One species alone has an evenness of zero: there is no spread
across species to measure. -/
theorem evennessPercent_singleton (n : Nat) :
    evennessPercent [n] = 0 := by
  simp [evennessPercent, shannonScaled_singleton]

/-- Concrete case: two species of 10 individuals each are spread
perfectly evenly, so the evenness is 100 percent. -/
theorem evennessPercent_example : evennessPercent [10, 10] = 100 := rfl

/-- Concrete case: four species of 5 individuals each are spread
perfectly evenly, so the evenness is 100 percent. -/
theorem evennessPercent_example_four :
    evennessPercent [5, 5, 5, 5] = 100 := rfl

/-- Concrete case: 90 individuals of one species and 10 of another
is an uneven spread, and the evenness is only 30 percent. -/
theorem evennessPercent_example_uneven :
    evennessPercent [90, 10] = 30 := rfl

/-! ## Problem 29: Rarefaction curve form

Textbook rule: rarefaction asks how many species a smaller sample
would be expected to hold. As the sample grows, the expected species
count rises, but it rises ever more slowly and it can never pass the
species count of the full sample: the curve bends toward that total
and saturates there. The standard saturating form recorded here is
`Smax * n / (n + h)`, where `Smax` is the full species count, `n` is
the subsample size, and `h` is the subsample size at which half of
`Smax` is reached. No sample gives no species, and with no half
saturation size a positive sample gives the whole count.
-/

/-- Expected species in a subsample, in the saturating rarefaction
form: the full count `maxSpecies` times the subsample size `sample`,
divided by the subsample size plus the half saturation size
`halfSat`, and never above the full count. -/
def rarefactionCurve (maxSpecies halfSat sample : Nat) : Nat :=
  min maxSpecies (maxSpecies * sample / (sample + halfSat))

/-- A subsample of size zero holds no species. -/
theorem rarefactionCurve_zero_sample (maxSpecies halfSat : Nat) :
    rarefactionCurve maxSpecies halfSat 0 = 0 := by
  simp [rarefactionCurve]

/-- With no species in the full sample, rarefaction gives none. -/
theorem rarefactionCurve_zero_max (halfSat sample : Nat) :
    rarefactionCurve 0 halfSat sample = 0 := by
  simp [rarefactionCurve]

/-- Rarefaction never passes the species count of the full sample:
the curve saturates at that count. -/
theorem rarefactionCurve_le_max (maxSpecies halfSat sample : Nat) :
    rarefactionCurve maxSpecies halfSat sample ≤ maxSpecies :=
  Nat.min_le_left _ _

/-- With a half saturation size of zero, any positive subsample
already gives the full species count: the curve is saturated. -/
theorem rarefactionCurve_no_halfSat (maxSpecies sample : Nat)
    (h : 0 < sample) :
    rarefactionCurve maxSpecies 0 sample = maxSpecies := by
  unfold rarefactionCurve
  rw [Nat.add_zero, Nat.mul_div_cancel maxSpecies h]
  exact Nat.min_self _

/-- Concrete case: a full count of 100 species with a half
saturation size of 10 gives 50 species at a subsample of 10, half
the full count at the half saturation size. -/
theorem rarefactionCurve_example : rarefactionCurve 100 10 10 = 50 := rfl

/-- Concrete case: the same curve gives 90 species at a subsample
of 90, closing on the full count of 100 but not passing it. -/
theorem rarefactionCurve_example_two :
    rarefactionCurve 100 10 90 = 90 := rfl

/-! ## Problem 30: Habitat patch connectivity

Textbook rule: a habitat patch is connected when other patches lie
within the distance its species can disperse. A patch with no patch
inside that dispersal distance is isolated, a patch whose neighbours
all lie inside it is fully connected, and the connected neighbours
never pass the neighbours there are. Connectivity here is counted
patch by patch from the distances to the other patches.
-/

/-- Connected neighbours of one patch: the count of the other
patches whose distance from it is at or below the dispersal
distance `threshold`, one distance per other patch. -/
def connectedNeighbours (threshold : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => (if d ≤ threshold then 1 else 0) +
      connectedNeighbours threshold ds

/-- A patch with no other patches has no connected neighbours. -/
theorem connectedNeighbours_nil (threshold : Nat) :
    connectedNeighbours threshold [] = 0 := rfl

/-- A neighbour inside the dispersal distance adds exactly one
connected neighbour. -/
theorem connectedNeighbours_cons_le (threshold d : Nat)
    (ds : List Nat) (h : d ≤ threshold) :
    connectedNeighbours threshold (d :: ds) =
      1 + connectedNeighbours threshold ds := by
  simp [connectedNeighbours, h]

/-- A neighbour beyond the dispersal distance adds no connected
neighbour: that neighbour does not connect the patch. -/
theorem connectedNeighbours_cons_far (threshold d : Nat)
    (ds : List Nat) (h : threshold < d) :
    connectedNeighbours threshold (d :: ds) =
      connectedNeighbours threshold ds := by
  simp [connectedNeighbours, show ¬ d ≤ threshold by omega]

/-- The connected neighbours never pass the number of other
patches: connectivity is a share of the patches there are. -/
theorem connectedNeighbours_le_length (threshold : Nat) :
    ∀ ds : List Nat, connectedNeighbours threshold ds ≤ ds.length := by
  intro ds
  induction ds with
  | nil => exact Nat.zero_le _
  | cons d ds ih =>
    unfold connectedNeighbours
    by_cases h : d ≤ threshold
    · rw [if_pos h]
      simp only [List.length_cons]
      omega
    · rw [if_neg h]
      simp only [List.length_cons]
      omega

/-- Connectivity of a patch in percent: its connected neighbours
as a percent of its other patches, capped at 100. -/
def connectivityPercent (threshold : Nat) (distances : List Nat) : Nat :=
  min 100 (connectedNeighbours threshold distances * 100 /
    distances.length)

/-- Connectivity never passes 100 percent. -/
theorem connectivityPercent_le (threshold : Nat) (distances : List Nat) :
    connectivityPercent threshold distances ≤ 100 :=
  Nat.min_le_left _ _

/-- A patch with no other patches has a connectivity of zero. -/
theorem connectivityPercent_nil (threshold : Nat) :
    connectivityPercent threshold [] = 0 := by
  simp [connectivityPercent, connectedNeighbours]

/-- Concrete case: distances 5, 30 and 10 with a dispersal distance
of 20 give 2 connected neighbours, the patch at distance 30 is too
far away to connect. -/
theorem connectedNeighbours_example :
    connectedNeighbours 20 [5, 30, 10] = 2 := rfl

/-- Concrete case: distances 5, 10 and 20 with a dispersal distance
of 20 are all connected, so the connectivity is 100 percent. -/
theorem connectivityPercent_example :
    connectivityPercent 20 [5, 10, 20] = 100 := rfl

/-! ## Problem 31: Edge effect depth

Textbook rule: conditions at the edge of a habitat patch differ
from the interior, and those edge effects reach a fixed depth into
the patch from every side. A square patch of a given side keeps an
interior square whose side is the patch side minus twice the edge
depth, the rest of the patch is edge habitat, and when the edge
depth reaches half the side there is no interior left at all.
-/

/-- Side of the interior square of a square patch: the patch
`side` minus the edge effect `depth` taken off both sides. -/
def interiorSide (side depth : Nat) : Nat :=
  side - 2 * depth

/-- With no edge effect depth, the whole side is interior. -/
theorem interiorSide_zero_depth (side : Nat) :
    interiorSide side 0 = side := by
  simp [interiorSide]

/-- The interior side never passes the patch side. -/
theorem interiorSide_le (side depth : Nat) :
    interiorSide side depth ≤ side :=
  Nat.sub_le _ _

/-- When the edge depth reaches half the patch side, no interior
side is left: the edge effect fills the patch. -/
theorem interiorSide_eq_zero_of_le (side depth : Nat)
    (h : side ≤ 2 * depth) : interiorSide side depth = 0 := by
  unfold interiorSide
  omega

/-- Interior area of a square patch: the interior side squared. -/
def interiorArea (side depth : Nat) : Nat :=
  interiorSide side depth ^ 2

/-- The interior area never passes the whole patch area. -/
theorem interiorArea_le_total (side depth : Nat) :
    interiorArea side depth ≤ side ^ 2 := by
  unfold interiorArea
  exact Nat.pow_le_pow_left (interiorSide_le side depth) 2

/-- Edge habitat area of a square patch: the whole patch area
minus the interior area. -/
def edgeArea (side depth : Nat) : Nat :=
  side ^ 2 - interiorArea side depth

/-- The edge area plus the interior area recover the whole patch
area exactly: a patch splits into edge habitat and interior. -/
theorem edgeArea_add_interior (side depth : Nat) :
    edgeArea side depth + interiorArea side depth = side ^ 2 := by
  unfold edgeArea
  exact Nat.sub_add_cancel (interiorArea_le_total side depth)

/-- Concrete case: a patch of side 100 with an edge depth of 10
keeps an interior side of 80. -/
theorem interiorSide_example : interiorSide 100 10 = 80 := rfl

/-- Concrete case: that patch keeps an interior area of 6400 out
of a total area of 10000, so the edge area is 3600. -/
theorem edgeArea_example : edgeArea 100 10 = 3600 := rfl

/-! ## Problem 32: Corridor use by animals

Textbook rule: animals move between habitat patches along a
corridor, and how many can use it in a period is set both by how
many animals try to move and by the corridor itself: a wider
corridor passes more animals per period, a corridor of no width
passes none, and no more animals arrive than set out along it,
because some are lost on the way.
-/

/-- Animals that move along a corridor in one period: the
`animals` trying to move, capped at the corridor capacity, which
is its `width` times the animals `perWidth` that one unit of
width passes per period. -/
def corridorMovers (animals width perWidth : Nat) : Nat :=
  min animals (width * perWidth)

/-- No more animals move than try to move. -/
theorem corridorMovers_le_animals (animals width perWidth : Nat) :
    corridorMovers animals width perWidth ≤ animals :=
  Nat.min_le_left _ _

/-- No more animals move than the corridor can pass in a period:
the corridor width sets the cap. -/
theorem corridorMovers_le_capacity (animals width perWidth : Nat) :
    corridorMovers animals width perWidth ≤ width * perWidth :=
  Nat.min_le_right _ _

/-- A corridor of no width passes no animals at all. -/
theorem corridorMovers_zero_width (animals perWidth : Nat) :
    corridorMovers animals 0 perWidth = 0 := by
  simp [corridorMovers]

/-- When the corridor can pass every animal trying to move, all
of them move: the cap does not bind. -/
theorem corridorMovers_all (animals width perWidth : Nat)
    (h : animals ≤ width * perWidth) :
    corridorMovers animals width perWidth = animals := by
  unfold corridorMovers
  omega

/-- Animals that arrive through the corridor: the movers minus
the `losses` lost on the way along the corridor. -/
def corridorArrivals (animals width perWidth losses : Nat) : Nat :=
  corridorMovers animals width perWidth - losses

/-- The arrivals plus the losses recover the movers exactly, when
the losses do not pass the movers: the corridor only moves
animals between the arrived and the lost counts. -/
theorem corridorArrivals_add_losses (animals width perWidth
    losses : Nat) (h : losses ≤ corridorMovers animals width perWidth) :
    corridorArrivals animals width perWidth losses + losses =
      corridorMovers animals width perWidth := by
  unfold corridorArrivals
  exact Nat.sub_add_cancel h

/-- Arrivals never pass the movers: a corridor delivers at most
the animals that set out along it. -/
theorem corridorArrivals_le_movers (animals width perWidth
    losses : Nat) :
    corridorArrivals animals width perWidth losses ≤
      corridorMovers animals width perWidth := by
  unfold corridorArrivals
  exact Nat.sub_le _ _

/-- Concrete case: 50 animals try to move along a corridor of
width 3 passing 10 animals per unit of width, so 30 move. -/
theorem corridorMovers_example : corridorMovers 50 3 10 = 30 := rfl

/-- Concrete case: of those 30 movers, 5 are lost on the way, so
25 animals arrive through the corridor. -/
theorem corridorArrivals_example :
    corridorArrivals 50 3 10 5 = 25 := rfl

/-! ## Problem 33: Island biogeography balance

Textbook rule: the species count on an island is a balance between
immigration and extinction. Immigration comes from the mainland pool
of species not yet on the island, so it falls as the island fills:
when the island already holds every pool species there is nothing
left to immigrate. Extinction removes species already present. The
island count after a period is the count present plus the new
immigrants, minus the species lost, and it never passes the pool.
-/

/-- New species immigrating to an island in one period: half of the
mainland pool species not yet on the island, in whole species. -/
def islandImmigration (pool species : Nat) : Nat :=
  (pool - species) / 2

/-- Immigration never passes the pool species not yet on the island:
only missing species can immigrate. -/
theorem islandImmigration_le_missing (pool species : Nat) :
    islandImmigration pool species ≤ pool - species :=
  Nat.div_le_self _ _

/-- When the island holds every pool species, immigration is zero:
the immigration side of the balance shuts off at the pool. -/
theorem islandImmigration_zero_at_pool (pool : Nat) :
    islandImmigration pool pool = 0 := by
  simp [islandImmigration]

/-- Species on an island after one period: the species present plus
the immigrants, minus the `extinct` species lost in the period. -/
def islandSpeciesNext (pool species extinct : Nat) : Nat :=
  species + islandImmigration pool species - extinct

/-- The island count after one period never passes the mainland
pool, when the count started at or below the pool: immigration
cannot create species outside the pool. -/
theorem islandSpeciesNext_le_pool (pool species extinct : Nat)
    (h : species ≤ pool) :
    islandSpeciesNext pool species extinct ≤ pool := by
  have h1 : islandImmigration pool species ≤ pool - species :=
    islandImmigration_le_missing pool species
  unfold islandSpeciesNext
  omega

/-- The species after one period plus the species lost recover the
species present plus the immigrants exactly, when the losses fit:
the balance only moves species between the present and lost counts. -/
theorem islandSpeciesNext_add_extinct (pool species extinct : Nat)
    (h : extinct ≤ species + islandImmigration pool species) :
    islandSpeciesNext pool species extinct + extinct =
      species + islandImmigration pool species := by
  unfold islandSpeciesNext
  exact Nat.sub_add_cancel h

/-- With no extinctions, the island simply gains its immigrants. -/
theorem islandSpeciesNext_no_extinction (pool species : Nat) :
    islandSpeciesNext pool species 0 =
      species + islandImmigration pool species := by
  simp [islandSpeciesNext]

/-- Concrete case: a pool of 100 species and 40 species on the
island give 30 immigrants in one period. -/
theorem islandImmigration_example : islandImmigration 100 40 = 30 := rfl

/-- Concrete case: 40 species on the island, 30 immigrants and 5
extinctions leave 65 species, the balance of the two flows. -/
theorem islandSpeciesNext_example :
    islandSpeciesNext 100 40 5 = 65 := rfl

/-! ## Problem 34: Local adaptation gradient

Textbook rule: a population is best adapted to its home site. Its
fitness is highest at home and falls as the site it is moved to
differs more from home: each unit of distance along the gradient
costs a fixed amount of fitness, a site far enough away costs the
whole fitness, and at home there is no cost at all.
-/

/-- Fitness lost along an adaptation gradient: the `distance` from
the home site times the loss `perDistance` per unit of distance,
capped at the home fitness `homeFitness`. -/
def adaptationLoss (homeFitness distance perDistance : Nat) : Nat :=
  min homeFitness (distance * perDistance)

/-- The adaptation loss never passes the home fitness. -/
theorem adaptationLoss_le (homeFitness distance perDistance : Nat) :
    adaptationLoss homeFitness distance perDistance ≤ homeFitness :=
  Nat.min_le_left _ _

/-- Fitness at a site along the gradient: the home fitness minus
the adaptation loss for that site's distance from home. -/
def localFitness (homeFitness distance perDistance : Nat) : Nat :=
  homeFitness - adaptationLoss homeFitness distance perDistance

/-- The fitness at a site plus the loss there recover the home
fitness exactly: the gradient only splits fitness between the
fitness kept and the fitness lost. -/
theorem localFitness_add_loss (homeFitness distance perDistance : Nat) :
    localFitness homeFitness distance perDistance +
      adaptationLoss homeFitness distance perDistance = homeFitness := by
  have h1 : adaptationLoss homeFitness distance perDistance ≤ homeFitness :=
    adaptationLoss_le homeFitness distance perDistance
  unfold localFitness
  omega

/-- Fitness along the gradient never passes the home fitness: home
is the best site. -/
theorem localFitness_le (homeFitness distance perDistance : Nat) :
    localFitness homeFitness distance perDistance ≤ homeFitness := by
  unfold localFitness
  exact Nat.sub_le _ _

/-- At the home site itself, at distance zero, fitness is the full
home fitness: there is no adaptation loss at home. -/
theorem localFitness_home (homeFitness perDistance : Nat) :
    localFitness homeFitness 0 perDistance = homeFitness := by
  simp [localFitness, adaptationLoss]

/-- A site far enough away, whose distance cost reaches the home
fitness, leaves no fitness at all. -/
theorem localFitness_far (homeFitness distance perDistance : Nat)
    (h : homeFitness ≤ distance * perDistance) :
    localFitness homeFitness distance perDistance = 0 := by
  have h1 : adaptationLoss homeFitness distance perDistance =
      homeFitness := by
    unfold adaptationLoss
    omega
  unfold localFitness
  rw [h1]
  exact Nat.sub_self _

/-- Concrete case: a home fitness of 100, a distance of 3 and a
loss of 10 per unit of distance leave a fitness of 70. -/
theorem localFitness_example : localFitness 100 3 10 = 70 := rfl

/-- Concrete case: a home fitness of 100, a distance of 20 and a
loss of 10 per unit of distance leave no fitness at all. -/
theorem localFitness_example_far : localFitness 100 20 10 = 0 := rfl

/-! ## Problem 35: Phenology shift with warming

Textbook rule: as the climate warms, seasonal events such as
flowering or migration happen earlier. Each degree of warming
shifts the event earlier by a fixed number of days, so more warming
means an earlier event, no warming means no shift, and the event
day cannot move before the start of the season count.
-/

/-- Days an event shifts earlier: the `warming` in degrees times
the shift `perDegree` per degree, capped at the event's usual
day `baseDay`, since the shifted day cannot pass day zero. -/
def phenologyShift (baseDay warming perDegree : Nat) : Nat :=
  min baseDay (warming * perDegree)

/-- The shift never passes the event's usual day. -/
theorem phenologyShift_le (baseDay warming perDegree : Nat) :
    phenologyShift baseDay warming perDegree ≤ baseDay :=
  Nat.min_le_left _ _

/-- The day of an event after warming: its usual day `baseDay`
minus the shift the warming causes. -/
def phenologyDay (baseDay warming perDegree : Nat) : Nat :=
  baseDay - phenologyShift baseDay warming perDegree

/-- The shifted day plus the shift recover the usual day exactly:
warming only moves the event between its usual day and the shift. -/
theorem phenologyDay_add_shift (baseDay warming perDegree : Nat) :
    phenologyDay baseDay warming perDegree +
      phenologyShift baseDay warming perDegree = baseDay := by
  have h1 : phenologyShift baseDay warming perDegree ≤ baseDay :=
    phenologyShift_le baseDay warming perDegree
  unfold phenologyDay
  omega

/-- Warming never makes an event later than its usual day: the
shift is always toward earlier, never later. -/
theorem phenologyDay_le (baseDay warming perDegree : Nat) :
    phenologyDay baseDay warming perDegree ≤ baseDay := by
  unfold phenologyDay
  exact Nat.sub_le _ _

/-- With no warming, the event stays on its usual day. -/
theorem phenologyDay_no_warming (baseDay perDegree : Nat) :
    phenologyDay baseDay 0 perDegree = baseDay := by
  simp [phenologyDay, phenologyShift]

/-- Warming large enough to shift the event by its whole usual day
moves the event to day zero, the start of the season count. -/
theorem phenologyDay_heavy (baseDay warming perDegree : Nat)
    (h : baseDay ≤ warming * perDegree) :
    phenologyDay baseDay warming perDegree = 0 := by
  have h1 : phenologyShift baseDay warming perDegree = baseDay := by
    unfold phenologyShift
    omega
  unfold phenologyDay
  rw [h1]
  exact Nat.sub_self _

/-- Concrete case: an event usually on day 120, with 3 degrees of
warming at 5 days per degree, shifts 15 days earlier to day 105. -/
theorem phenologyDay_example : phenologyDay 120 3 5 = 105 := rfl

/-- Concrete case: an event usually on day 90, with 2 degrees of
warming at 4 days per degree, shifts to day 82. -/
theorem phenologyDay_example_two : phenologyDay 90 2 4 = 82 := rfl

/-! ## Problem 36: Giving-up density in foraging

Textbook rule: a forager working a food patch leaves when the food
density left in the patch falls to its giving-up density. That
density is the sum of the costs of foraging: the metabolic cost,
the predation cost and the missed opportunity cost of staying. A
patch that starts below the giving-up density is left at once, and
the food taken plus the food left recover the patch exactly.
-/

/-- The giving-up density of a forager: its metabolic cost plus
its predation cost plus its missed opportunity cost, all in the
same food density units. -/
def givingUpDensity (metabolic predation missed : Nat) : Nat :=
  metabolic + predation + missed

/-- The giving-up density, written out as the sum of its costs. -/
theorem givingUpDensity_eq (metabolic predation missed : Nat) :
    givingUpDensity metabolic predation missed =
      metabolic + predation + missed := rfl

/-- The giving-up density is at least the metabolic cost alone:
every cost adds to the density at which the forager gives up. -/
theorem givingUpDensity_ge_metabolic (metabolic predation missed : Nat) :
    metabolic ≤ givingUpDensity metabolic predation missed := by
  unfold givingUpDensity
  omega

/-- With no costs at all, the giving-up density is zero: a forager
with nothing to lose takes the patch down to nothing. -/
theorem givingUpDensity_zero_costs : givingUpDensity 0 0 0 = 0 := rfl

/-- Food density left in a patch when the forager gives up: the
giving-up density, or the whole patch if it started below that
density and is left at once. -/
def patchRemaining (initial metabolic predation missed : Nat) : Nat :=
  min initial (givingUpDensity metabolic predation missed)

/-- The food left never passes the food the patch started with. -/
theorem patchRemaining_le_initial (initial metabolic predation
    missed : Nat) :
    patchRemaining initial metabolic predation missed ≤ initial :=
  Nat.min_le_left _ _

/-- The food left never passes the giving-up density: the forager
stops at that density and takes nothing below it. -/
theorem patchRemaining_le_givingUp (initial metabolic predation
    missed : Nat) :
    patchRemaining initial metabolic predation missed ≤
      givingUpDensity metabolic predation missed :=
  Nat.min_le_right _ _

/-- When the giving-up density fits in the patch, the forager
leaves exactly the giving-up density behind. -/
theorem patchRemaining_eq_givingUp (initial metabolic predation
    missed : Nat)
    (h : givingUpDensity metabolic predation missed ≤ initial) :
    patchRemaining initial metabolic predation missed =
      givingUpDensity metabolic predation missed := by
  unfold patchRemaining
  omega

/-- Food taken from a patch: the starting density minus the
density left when the forager gives up. -/
def harvestedAmount (initial metabolic predation missed : Nat) : Nat :=
  initial - patchRemaining initial metabolic predation missed

/-- The food taken plus the food left recover the patch exactly:
foraging only splits the patch between the taken and left counts. -/
theorem harvestedAmount_add_remaining (initial metabolic predation
    missed : Nat) :
    harvestedAmount initial metabolic predation missed +
      patchRemaining initial metabolic predation missed = initial := by
  have h1 : patchRemaining initial metabolic predation missed ≤ initial :=
    patchRemaining_le_initial initial metabolic predation missed
  unfold harvestedAmount
  omega

/-- A patch starting at or below the giving-up density gives the
forager nothing: it is left at once, untouched. -/
theorem harvestedAmount_zero_of_le (initial metabolic predation
    missed : Nat)
    (h : initial ≤ givingUpDensity metabolic predation missed) :
    harvestedAmount initial metabolic predation missed = 0 := by
  have h1 : patchRemaining initial metabolic predation missed =
      initial := by
    unfold patchRemaining
    omega
  unfold harvestedAmount
  rw [h1]
  exact Nat.sub_self _

/-- Concrete case: costs of 5, 3 and 2 give a giving-up density
of 10. -/
theorem givingUpDensity_example : givingUpDensity 5 3 2 = 10 := rfl

/-- Concrete case: a patch of 100 with a giving-up density of 10
is left with 10, so the forager takes 90. -/
theorem harvestedAmount_example :
    harvestedAmount 100 5 3 2 = 90 := rfl

/-- Concrete case: a patch of 8, below the giving-up density of
10, is left untouched and the forager takes nothing. -/
theorem harvestedAmount_example_poor :
    harvestedAmount 8 5 3 2 = 0 := rfl

/-! ## Problem 37: Extinction risk from range size

Textbook rule: a species with a small geographic range is at higher
extinction risk than a species with a large range. A local disaster,
a disease or a habitat loss can reach the whole population at once
when the range is small, while a wide range leaves refuges. The risk
recorded here is the shortfall of the range below a safe range size:
the further the range falls below the safe size, the higher the
risk, a range at or above the safe size has no shortfall at all,
and a larger range never has a larger shortfall.
-/

/-- Extinction risk from range size: the shortfall of the species
range `range` below the safe range size `safeRange`, in the same
area units. A bigger shortfall means a higher risk. -/
def extinctionRisk (safeRange range : Nat) : Nat :=
  safeRange - range

/-- The risk never passes the safe range size itself. -/
theorem extinctionRisk_le (safeRange range : Nat) :
    extinctionRisk safeRange range ≤ safeRange :=
  Nat.sub_le _ _

/-- When the range is at or below the safe size, the risk plus the
range recover the safe size exactly: the range splits into the part
present and the shortfall that puts the species at risk. -/
theorem extinctionRisk_add_range (safeRange range : Nat)
    (h : range ≤ safeRange) :
    extinctionRisk safeRange range + range = safeRange := by
  unfold extinctionRisk
  exact Nat.sub_add_cancel h

/-- A range at or above the safe size has no extinction risk from
range size: the shortfall is zero. -/
theorem extinctionRisk_zero_of_ge (safeRange range : Nat)
    (h : safeRange ≤ range) : extinctionRisk safeRange range = 0 := by
  unfold extinctionRisk
  omega

/-- The risk is positive exactly when the range is below the safe
size: that comparison is the whole risk test. -/
theorem extinctionRisk_pos_iff (safeRange range : Nat) :
    0 < extinctionRisk safeRange range ↔ range < safeRange := by
  unfold extinctionRisk
  omega

/-- A larger range never has a larger risk: risk falls, or stays,
as the range grows. -/
theorem extinctionRisk_mono_range (safeRange range₁ range₂ : Nat)
    (h : range₁ ≤ range₂) :
    extinctionRisk safeRange range₂ ≤ extinctionRisk safeRange range₁ := by
  unfold extinctionRisk
  omega

/-- Concrete case: a safe range of 100 and a range of 30 give a
risk shortfall of 70. -/
theorem extinctionRisk_example : extinctionRisk 100 30 = 70 := rfl

/-- Concrete case: a safe range of 100 and a range of 120 give no
risk shortfall at all. -/
theorem extinctionRisk_example_safe : extinctionRisk 100 120 = 0 := rfl

/-! ## Problem 38: Minimum viable population

Textbook rule: a population below its minimum viable population
size cannot be expected to persist: random deaths, inbreeding and
bad years can wipe it out even in good habitat. A population at or
above that minimum is viable on size alone, and the further it sits
below the minimum, the larger the deficit that recovery must close.
The deficit recorded here is the minimum minus the population,
capped at zero once the population reaches the minimum.
-/

/-- The minimum viable population deficit: how far the population
`pop` falls below the minimum viable size `threshold`, in whole
individuals. Zero means the population is viable on size alone. -/
def mvpDeficit (threshold pop : Nat) : Nat :=
  threshold - pop

/-- The deficit never passes the minimum viable size itself. -/
theorem mvpDeficit_le (threshold pop : Nat) :
    mvpDeficit threshold pop ≤ threshold :=
  Nat.sub_le _ _

/-- When the population is at or below the minimum, the deficit
plus the population recover the minimum exactly: recovery must add
exactly the deficit to reach viability. -/
theorem mvpDeficit_add_pop (threshold pop : Nat) (h : pop ≤ threshold) :
    mvpDeficit threshold pop + pop = threshold := by
  unfold mvpDeficit
  exact Nat.sub_add_cancel h

/-- The deficit is zero exactly when the population reaches the
minimum viable size: that comparison is the viability test. -/
theorem mvpDeficit_eq_zero_iff (threshold pop : Nat) :
    mvpDeficit threshold pop = 0 ↔ threshold ≤ pop := by
  unfold mvpDeficit
  omega

/-- The deficit is positive exactly when the population is below
the minimum viable size. -/
theorem mvpDeficit_pos_iff (threshold pop : Nat) :
    0 < mvpDeficit threshold pop ↔ pop < threshold := by
  unfold mvpDeficit
  omega

/-- A larger population never has a larger deficit: the deficit
falls, or stays, as the population grows toward the minimum. -/
theorem mvpDeficit_mono_pop (threshold pop₁ pop₂ : Nat)
    (h : pop₁ ≤ pop₂) :
    mvpDeficit threshold pop₂ ≤ mvpDeficit threshold pop₁ := by
  unfold mvpDeficit
  omega

/-- Concrete case: a minimum of 50 and a population of 30 leave a
deficit of 20 individuals to close. -/
theorem mvpDeficit_example : mvpDeficit 50 30 = 20 := rfl

/-- Concrete case: a minimum of 50 and a population of 80 leave no
deficit: the population is viable on size alone. -/
theorem mvpDeficit_example_viable : mvpDeficit 50 80 = 0 := rfl

/-! ## Problem 39: Invasive spread speed

Textbook rule: an invasive species spreads outward from where it
was introduced. In each period the front of the spread advances by
the spread speed, the distance covered in one period, so after a
number of periods the front sits at the starting point plus the
speed times the number of periods. A faster invader reaches
further in the same time, more periods always move the front
further or leave it where it was, and a speed of zero means the
invasion does not spread at all.
-/

/-- Position of the spread front of an invasion: the starting
position `start` plus the spread `speed` per period times the
number of `periods` elapsed, in the same distance units. -/
def spreadFront (start speed periods : Nat) : Nat :=
  start + speed * periods

/-- No periods elapsed leaves the front at the starting position:
the invasion has not spread yet. -/
theorem spreadFront_zero_periods (start speed : Nat) :
    spreadFront start speed 0 = start := by
  simp [spreadFront]

/-- The front never moves behind the starting position. -/
theorem spreadFront_ge_start (start speed periods : Nat) :
    start ≤ spreadFront start speed periods := by
  unfold spreadFront
  exact Nat.le_add_right _ _

/-- Each extra period advances the front by exactly the spread
speed: the front moves at a constant speed. -/
theorem spreadFront_step (start speed periods : Nat) :
    spreadFront start speed (periods + 1) =
      spreadFront start speed periods + speed := by
  unfold spreadFront
  rw [Nat.mul_succ]
  omega

/-- A faster invader never has a front behind a slower one after
the same number of periods: the front is monotone in the speed. -/
theorem spreadFront_mono_speed (start speed₁ speed₂ periods : Nat)
    (h : speed₁ ≤ speed₂) :
    spreadFront start speed₁ periods ≤
      spreadFront start speed₂ periods := by
  unfold spreadFront
  have h1 : speed₁ * periods ≤ speed₂ * periods :=
    Nat.mul_le_mul_right periods h
  omega

/-- More periods never move the front back: the front is monotone
in the number of periods elapsed. -/
theorem spreadFront_mono_periods (start speed periods₁ periods₂ : Nat)
    (h : periods₁ ≤ periods₂) :
    spreadFront start speed periods₁ ≤
      spreadFront start speed periods₂ := by
  unfold spreadFront
  have h1 : speed * periods₁ ≤ speed * periods₂ :=
    Nat.mul_le_mul_left speed h
  omega

/-- An invader with spread speed zero never spreads: its front
stays at the starting position however long it is left. -/
theorem spreadFront_zero_speed (start periods : Nat) :
    spreadFront start 0 periods = start := by
  simp [spreadFront]

/-- Concrete case: an invasion starting at 10, spreading 5 units
per period, has its front at 30 after 4 periods. -/
theorem spreadFront_example : spreadFront 10 5 4 = 30 := rfl

/-- Concrete case: an invasion starting at 0, spreading 3 units
per period, has its front at 30 after 10 periods. -/
theorem spreadFront_example_two : spreadFront 0 3 10 = 30 := rfl

/-! ## Problem 40: Reserve design, one large or several small

Textbook rule: given the same total area to protect, one large
reserve keeps more usable habitat than several small reserves.
Every separate reserve loses habitat along its edges, where the
outside world presses in, so splitting the same total area into
more reserves repeats that edge loss more times and leaves less
effective habitat. With a single reserve the two designs agree,
and more fragments never leave more effective habitat.
-/

/-- Effective habitat in one large reserve: the total protected
area `total` minus one lot of edge loss `edgeLoss`. -/
def reserveEffectiveLarge (total edgeLoss : Nat) : Nat :=
  total - edgeLoss

/-- Effective habitat in several small reserves with the same
total area: the total area minus one lot of edge loss for each
of the `count` separate reserves. -/
def reserveEffectiveSmall (total count edgeLoss : Nat) : Nat :=
  total - count * edgeLoss

/-- One large reserve never keeps more than the total area. -/
theorem reserveEffectiveLarge_le (total edgeLoss : Nat) :
    reserveEffectiveLarge total edgeLoss ≤ total :=
  Nat.sub_le _ _

/-- Several small reserves never keep more than the total area. -/
theorem reserveEffectiveSmall_le (total count edgeLoss : Nat) :
    reserveEffectiveSmall total count edgeLoss ≤ total :=
  Nat.sub_le _ _

/-- With a single small reserve, the two designs agree exactly:
one reserve of the total area is the large design. -/
theorem reserveEffectiveSmall_one (total edgeLoss : Nat) :
    reserveEffectiveSmall total 1 edgeLoss =
      reserveEffectiveLarge total edgeLoss := by
  simp [reserveEffectiveSmall, reserveEffectiveLarge]

/-- One large reserve keeps at least as much effective habitat as
several small reserves of the same total area, whenever there is
at least one small reserve: the large design wins on edge loss. -/
theorem reserveEffectiveSmall_le_large (total count edgeLoss : Nat)
    (h : 1 ≤ count) :
    reserveEffectiveSmall total count edgeLoss ≤
      reserveEffectiveLarge total edgeLoss := by
  have h1 : edgeLoss ≤ count * edgeLoss := by
    calc edgeLoss = 1 * edgeLoss := (Nat.one_mul edgeLoss).symm
    _ ≤ count * edgeLoss := Nat.mul_le_mul_right edgeLoss h
  unfold reserveEffectiveSmall reserveEffectiveLarge
  omega

/-- Splitting the same total area into more reserves never leaves
more effective habitat: effective habitat falls, or stays, as the
fragment count grows. -/
theorem reserveEffectiveSmall_mono_count (total count₁ count₂
    edgeLoss : Nat) (h : count₁ ≤ count₂) :
    reserveEffectiveSmall total count₂ edgeLoss ≤
      reserveEffectiveSmall total count₁ edgeLoss := by
  have h1 : count₁ * edgeLoss ≤ count₂ * edgeLoss :=
    Nat.mul_le_mul_right edgeLoss h
  unfold reserveEffectiveSmall
  omega

/-- Concrete case: one large reserve of 100 units with an edge
loss of 10 keeps 90 units of effective habitat. -/
theorem reserveEffectiveLarge_example :
    reserveEffectiveLarge 100 10 = 90 := rfl

/-- Concrete case: the same 100 units split into 4 small reserves,
each losing 10 units to its edges, keep only 60 units, less than
the 90 units the one large reserve keeps. -/
theorem reserveEffectiveSmall_example :
    reserveEffectiveSmall 100 4 10 = 60 := rfl

/-! ## Problem 43: Wildlife disease spillover path

Textbook rule: a wildlife disease reaches people along a spillover
path. Infected wildlife pass the disease to livestock or another
bridge host, and cases in the bridge host then pass it on to people.
Each step of the path is limited by the hosts present at that step,
no infected wildlife means no spillover at all, and more infected
wildlife never means fewer human cases at the end of the path.
-/

/-- Bridge host cases from wildlife: `wildInfected` infected wildlife
each account for `perWild` bridge host cases, capped at the bridge
host population `livestockPop` present. -/
def wildlifeToLivestock (wildInfected perWild livestockPop : Nat) : Nat :=
  min livestockPop (wildInfected * perWild)

/-- Bridge host cases never pass the bridge host population. -/
theorem wildlifeToLivestock_le (wildInfected perWild livestockPop : Nat) :
    wildlifeToLivestock wildInfected perWild livestockPop ≤ livestockPop :=
  Nat.min_le_left _ _

/-- Human cases from bridge host cases: `livestockCases` bridge cases
each account for `perCase` human cases, capped at the human
population `humanPop` exposed. -/
def livestockToHuman (livestockCases perCase humanPop : Nat) : Nat :=
  min humanPop (livestockCases * perCase)

/-- Human cases never pass the exposed human population. -/
theorem livestockToHuman_le (livestockCases perCase humanPop : Nat) :
    livestockToHuman livestockCases perCase humanPop ≤ humanPop :=
  Nat.min_le_left _ _

/-- Human cases at the end of the full spillover path: wildlife to
bridge host, then bridge host to people. -/
def spilloverPathCases (wildInfected perWild livestockPop perCase
    humanPop : Nat) : Nat :=
  livestockToHuman (wildlifeToLivestock wildInfected perWild livestockPop)
    perCase humanPop

/-- Human cases at the end of the path never pass the exposed human
population: the last step of the path caps the total. -/
theorem spilloverPathCases_le (wildInfected perWild livestockPop perCase
    humanPop : Nat) :
    spilloverPathCases wildInfected perWild livestockPop perCase
      humanPop ≤ humanPop :=
  livestockToHuman_le _ _ _

/-- With no infected wildlife there is no spillover: the path starts
empty, so it ends empty. -/
theorem spilloverPathCases_zero_wild (perWild livestockPop perCase
    humanPop : Nat) :
    spilloverPathCases 0 perWild livestockPop perCase humanPop = 0 := by
  simp [spilloverPathCases, wildlifeToLivestock, livestockToHuman]

/-- With a bridge step that passes nothing on, there is no spillover,
however much infected wildlife there is. -/
theorem spilloverPathCases_zero_bridge (wildInfected livestockPop perCase
    humanPop : Nat) :
    spilloverPathCases wildInfected 0 livestockPop perCase humanPop = 0 := by
  simp [spilloverPathCases, wildlifeToLivestock, livestockToHuman]

/-- More infected wildlife never means fewer human cases at the end
of the path: the path total is monotone in the wildlife cases. -/
theorem spilloverPathCases_mono_wild (wild₁ wild₂ perWild livestockPop
    perCase humanPop : Nat) (h : wild₁ ≤ wild₂) :
    spilloverPathCases wild₁ perWild livestockPop perCase humanPop ≤
      spilloverPathCases wild₂ perWild livestockPop perCase humanPop := by
  have h1 : wild₁ * perWild ≤ wild₂ * perWild :=
    Nat.mul_le_mul_right perWild h
  have h2 : wildlifeToLivestock wild₁ perWild livestockPop ≤
      wildlifeToLivestock wild₂ perWild livestockPop := by
    unfold wildlifeToLivestock
    omega
  have h3 : wildlifeToLivestock wild₁ perWild livestockPop * perCase ≤
      wildlifeToLivestock wild₂ perWild livestockPop * perCase :=
    Nat.mul_le_mul_right perCase h2
  unfold spilloverPathCases livestockToHuman
  omega

/-- Concrete case: 10 infected wildlife at 2 bridge cases each give
20 bridge cases, and at 1 human case each give 20 human cases. -/
theorem spilloverPathCases_example :
    spilloverPathCases 10 2 100 1 50 = 20 := rfl

/-- Concrete case: the path is capped at the last step, 10 infected
wildlife at 5 bridge cases each fill the 30 bridge hosts, and at 2
human cases each would give 60, capped at the 40 people exposed. -/
theorem spilloverPathCases_example_cap :
    spilloverPathCases 10 5 30 2 40 = 40 := rfl

/-! ## Problem 44: Restoration success measure

Textbook rule: a restoration project is measured against the target
it set, such as a target area of habitat restored. The restored
amount that counts is capped at the target, the shortfall is the
target minus what counts, and the project has succeeded exactly
when there is no shortfall left. The success percent is the counted
restored amount as a share of the target, so a project that reaches
its target scores the full hundred percent.
-/

/-- Restored amount that counts toward the target: the `restored`
amount capped at the `target`, since restoring past the target adds
nothing to the measure. -/
def restoredEffective (target restored : Nat) : Nat :=
  min target restored

/-- The counted restored amount never passes the target. -/
theorem restoredEffective_le_target (target restored : Nat) :
    restoredEffective target restored ≤ target :=
  Nat.min_le_left _ _

/-- The counted restored amount never passes what was restored. -/
theorem restoredEffective_le_restored (target restored : Nat) :
    restoredEffective target restored ≤ restored :=
  Nat.min_le_right _ _

/-- The restoration shortfall: how much of the target is still
missing after the restored amount has been counted. -/
def restorationDeficit (target restored : Nat) : Nat :=
  target - restoredEffective target restored

/-- The counted restored amount plus the shortfall recover the
target exactly: the measure only splits the target between what is
restored and what is still missing. -/
theorem restoredEffective_add_deficit (target restored : Nat) :
    restoredEffective target restored +
      restorationDeficit target restored = target := by
  have h1 : restoredEffective target restored ≤ target :=
    restoredEffective_le_target target restored
  unfold restorationDeficit
  omega

/-- The shortfall is zero exactly when the restored amount reaches
the target: that equality is the success test. -/
theorem restorationDeficit_eq_zero_iff (target restored : Nat) :
    restorationDeficit target restored = 0 ↔ target ≤ restored := by
  unfold restorationDeficit restoredEffective
  omega

/-- The shortfall is positive exactly when the restored amount is
still below the target. -/
theorem restorationDeficit_pos_iff (target restored : Nat) :
    0 < restorationDeficit target restored ↔ restored < target := by
  unfold restorationDeficit restoredEffective
  omega

/-- Restoring more never lowers the counted amount: the measure is
monotone in the restored amount. -/
theorem restoredEffective_mono_restored (target restored₁ restored₂ : Nat)
    (h : restored₁ ≤ restored₂) :
    restoredEffective target restored₁ ≤
      restoredEffective target restored₂ := by
  unfold restoredEffective
  omega

/-- Restoration success percent: the counted restored amount as a
percent share of the target. -/
def restorationPercent (target restored : Nat) : Nat :=
  restoredEffective target restored * 100 / target

/-- A project that restores nothing scores zero percent. -/
theorem restorationPercent_zero (target : Nat) :
    restorationPercent target 0 = 0 := by
  simp [restorationPercent, restoredEffective]

/-- A project that reaches its target scores the full hundred
percent: reaching the target is full success. -/
theorem restorationPercent_full (target restored : Nat)
    (h : target ≤ restored) (h0 : 0 < target) :
    restorationPercent target restored = 100 := by
  have h1 : restoredEffective target restored = target := by
    unfold restoredEffective
    omega
  unfold restorationPercent
  rw [h1]
  exact Nat.mul_div_cancel_left 100 h0

/-- Concrete case: restoring 80 of a target of 100 leaves a
shortfall of 20. -/
theorem restorationDeficit_example : restorationDeficit 100 80 = 20 := rfl

/-- Concrete case: restoring 80 of a target of 100 scores 80
percent. -/
theorem restorationPercent_example : restorationPercent 100 80 = 80 := rfl

/-- Concrete case: restoring 120 against a target of 100 still
scores 100 percent, not more: the measure is capped at the target. -/
theorem restorationPercent_example_cap :
    restorationPercent 100 120 = 100 := rfl

/-! ## Problem 45: Species range shift poleward

Textbook rule: as the climate warms, species shift their ranges
toward the poles, tracking the temperatures they are adapted to.
The centre of the range moves poleward by a fixed shift for each
decade of warming, so more decades move the centre further or leave
it where it was, and the centre can never pass the pole itself,
recorded here in tenths of a degree of latitude with the pole at
900.
-/

/-- Centre of a species range after `decades` of warming: the
starting latitude `start` plus `shiftPerDecade` tenths of a degree
per decade, capped at the pole at 900 tenths of a degree. -/
def rangeCentre (start shiftPerDecade decades : Nat) : Nat :=
  min 900 (start + shiftPerDecade * decades)

/-- The range centre never passes the pole. -/
theorem rangeCentre_le_pole (start shiftPerDecade decades : Nat) :
    rangeCentre start shiftPerDecade decades ≤ 900 :=
  Nat.min_le_left _ _

/-- The range centre never moves back toward the equator from where
it started, provided it started at or below the pole. -/
theorem rangeCentre_ge_start (start shiftPerDecade decades : Nat)
    (h : start ≤ 900) :
    start ≤ rangeCentre start shiftPerDecade decades := by
  unfold rangeCentre
  omega

/-- With no decades of warming the range has not shifted yet. -/
theorem rangeCentre_zero_decades (start shiftPerDecade : Nat) :
    rangeCentre start shiftPerDecade 0 = min 900 start := by
  simp [rangeCentre]

/-- With a shift rate of zero the range never moves, however many
decades pass. -/
theorem rangeCentre_zero_shift (start decades : Nat) (h : start ≤ 900) :
    rangeCentre start 0 decades = start := by
  unfold rangeCentre
  omega

/-- More decades of warming never move the centre back: the centre
is monotone in the number of decades. -/
theorem rangeCentre_mono_decades (start shiftPerDecade decades₁
    decades₂ : Nat) (h : decades₁ ≤ decades₂) :
    rangeCentre start shiftPerDecade decades₁ ≤
      rangeCentre start shiftPerDecade decades₂ := by
  have h1 : shiftPerDecade * decades₁ ≤ shiftPerDecade * decades₂ :=
    Nat.mul_le_mul_left shiftPerDecade h
  unfold rangeCentre
  omega

/-- A faster shift rate never leaves the centre behind a slower one
after the same number of decades. -/
theorem rangeCentre_mono_shift (start shift₁ shift₂ decades : Nat)
    (h : shift₁ ≤ shift₂) :
    rangeCentre start shift₁ decades ≤
      rangeCentre start shift₂ decades := by
  have h1 : shift₁ * decades ≤ shift₂ * decades :=
    Nat.mul_le_mul_right decades h
  unfold rangeCentre
  omega

/-- Concrete case: a range centred at 500 tenths of a degree,
shifting 15 tenths per decade, sits at 560 after 4 decades. -/
theorem rangeCentre_example : rangeCentre 500 15 4 = 560 := rfl

/-- Concrete case: the shift stops at the pole, a range centred at
880 shifting 15 tenths per decade for 4 decades sits at 900, not
940. -/
theorem rangeCentre_example_pole : rangeCentre 880 15 4 = 900 := rfl

/-! ## Problem 46: Ocean species depth shift

Textbook rule: as surface waters warm, ocean species shift deeper,
tracking the cooler water they are adapted to. A species moves
deeper by a fixed depth shift for each decade of warming, so more
decades move it deeper or leave it where it was, no warming leaves
its depth unchanged, and its depth can never pass the greatest
depth it can live at, its depth limit.
-/

/-- Depth of an ocean species after `decades` of warming: the
starting depth `start` plus `shiftPerDecade` depth units per decade,
capped at the species depth limit `depthLimit`. -/
def speciesDepth (start shiftPerDecade decades depthLimit : Nat) : Nat :=
  min depthLimit (start + shiftPerDecade * decades)

/-- A species never shifts deeper than its depth limit. -/
theorem speciesDepth_le_limit (start shiftPerDecade decades
    depthLimit : Nat) :
    speciesDepth start shiftPerDecade decades depthLimit ≤ depthLimit :=
  Nat.min_le_left _ _

/-- A species never shifts shallower than where it started, provided
it started at or below its depth limit. -/
theorem speciesDepth_ge_start (start shiftPerDecade decades
    depthLimit : Nat) (h : start ≤ depthLimit) :
    start ≤ speciesDepth start shiftPerDecade decades depthLimit := by
  unfold speciesDepth
  omega

/-- With no decades of warming the species has not shifted yet. -/
theorem speciesDepth_zero_decades (start shiftPerDecade depthLimit : Nat) :
    speciesDepth start shiftPerDecade 0 depthLimit =
      min depthLimit start := by
  simp [speciesDepth]

/-- With a shift rate of zero the species stays at its starting
depth, however many decades pass. -/
theorem speciesDepth_zero_shift (start decades depthLimit : Nat)
    (h : start ≤ depthLimit) :
    speciesDepth start 0 decades depthLimit = start := by
  unfold speciesDepth
  omega

/-- More decades of warming never move the species shallower: its
depth is monotone in the number of decades. -/
theorem speciesDepth_mono_decades (start shiftPerDecade decades₁
    decades₂ depthLimit : Nat) (h : decades₁ ≤ decades₂) :
    speciesDepth start shiftPerDecade decades₁ depthLimit ≤
      speciesDepth start shiftPerDecade decades₂ depthLimit := by
  have h1 : shiftPerDecade * decades₁ ≤ shiftPerDecade * decades₂ :=
    Nat.mul_le_mul_left shiftPerDecade h
  unfold speciesDepth
  omega

/-- A faster depth shift rate never leaves the species shallower
than a slower one after the same number of decades. -/
theorem speciesDepth_mono_shift (start shift₁ shift₂ decades
    depthLimit : Nat) (h : shift₁ ≤ shift₂) :
    speciesDepth start shift₁ decades depthLimit ≤
      speciesDepth start shift₂ decades depthLimit := by
  have h1 : shift₁ * decades ≤ shift₂ * decades :=
    Nat.mul_le_mul_right decades h
  unfold speciesDepth
  omega

/-- Concrete case: a species at 200 depth units, shifting 25 units
deeper per decade, sits at 300 after 4 decades. -/
theorem speciesDepth_example : speciesDepth 200 25 4 1000 = 300 := rfl

/-- Concrete case: the shift stops at the depth limit, a species at
950 shifting 25 units per decade for 4 decades sits at its limit of
1000, not 1050. -/
theorem speciesDepth_example_limit :
    speciesDepth 950 25 4 1000 = 1000 := rfl

/-! ## Problem 47: Fire regime change

Textbook rule: as the climate warms and dries, fires come more often.
The fire frequency rises by a fixed extra number of fires for each
decade of warming, so more decades never mean fewer fires, and the
area burned in a period is the number of fires times the area each
fire burns, capped at the total burnable area. A changed fire regime
is exactly this shift: shorter intervals between fires and more of
the landscape burned, up to the whole landscape.
-/

/-- Fires in a period after `decades` of warming: the base fire
count `baseFires` plus `extraPerDecade` extra fires per decade. -/
def fireFrequency (baseFires extraPerDecade decades : Nat) : Nat :=
  baseFires + extraPerDecade * decades

/-- Warming never lowers the fire frequency below its base count. -/
theorem fireFrequency_ge_base (baseFires extraPerDecade decades : Nat) :
    baseFires ≤ fireFrequency baseFires extraPerDecade decades := by
  unfold fireFrequency
  exact Nat.le_add_right _ _

/-- With no decades of warming the fire regime is unchanged. -/
theorem fireFrequency_zero_decades (baseFires extraPerDecade : Nat) :
    fireFrequency baseFires extraPerDecade 0 = baseFires := by
  simp [fireFrequency]

/-- With no extra fires per decade the regime never changes, however
many decades pass. -/
theorem fireFrequency_zero_extra (baseFires decades : Nat) :
    fireFrequency baseFires 0 decades = baseFires := by
  simp [fireFrequency]

/-- More decades of warming never mean fewer fires: the frequency is
monotone in the number of decades. -/
theorem fireFrequency_mono_decades (baseFires extraPerDecade decades₁
    decades₂ : Nat) (h : decades₁ ≤ decades₂) :
    fireFrequency baseFires extraPerDecade decades₁ ≤
      fireFrequency baseFires extraPerDecade decades₂ := by
  have h1 : extraPerDecade * decades₁ ≤ extraPerDecade * decades₂ :=
    Nat.mul_le_mul_left extraPerDecade h
  unfold fireFrequency
  omega

/-- A larger warming effect per decade never means fewer fires after
the same number of decades. -/
theorem fireFrequency_mono_extra (baseFires extra₁ extra₂ decades : Nat)
    (h : extra₁ ≤ extra₂) :
    fireFrequency baseFires extra₁ decades ≤
      fireFrequency baseFires extra₂ decades := by
  have h1 : extra₁ * decades ≤ extra₂ * decades :=
    Nat.mul_le_mul_right decades h
  unfold fireFrequency
  omega

/-- Area burned in a period: `fires` fires each burning `perFire`
area units, capped at the total burnable area `totalArea`. -/
def fireBurnedArea (totalArea perFire fires : Nat) : Nat :=
  min totalArea (perFire * fires)

/-- Fires never burn more than the total burnable area. -/
theorem fireBurnedArea_le_total (totalArea perFire fires : Nat) :
    fireBurnedArea totalArea perFire fires ≤ totalArea :=
  Nat.min_le_left _ _

/-- Area left unburned in a period. -/
def fireUnburnedArea (totalArea perFire fires : Nat) : Nat :=
  totalArea - fireBurnedArea totalArea perFire fires

/-- The burned area plus the unburned area recover the total area
exactly: a fire regime only splits the landscape between the burned
and the unburned counts. -/
theorem fireUnburnedArea_add_burned (totalArea perFire fires : Nat) :
    fireUnburnedArea totalArea perFire fires +
      fireBurnedArea totalArea perFire fires = totalArea := by
  have h1 : fireBurnedArea totalArea perFire fires ≤ totalArea :=
    fireBurnedArea_le_total totalArea perFire fires
  unfold fireUnburnedArea
  omega

/-- With no fires, nothing burns. -/
theorem fireBurnedArea_zero_fires (totalArea perFire : Nat) :
    fireBurnedArea totalArea perFire 0 = 0 := by
  simp [fireBurnedArea]

/-- When the fires together would burn at least the whole area, the
whole area burns: the regime saturates the landscape. -/
theorem fireBurnedArea_full (totalArea perFire fires : Nat)
    (h : totalArea ≤ perFire * fires) :
    fireBurnedArea totalArea perFire fires = totalArea := by
  unfold fireBurnedArea
  omega

/-- Concrete case: a base of 2 fires with 1 extra fire per decade
gives 7 fires after 5 decades. -/
theorem fireFrequency_example : fireFrequency 2 1 5 = 7 := rfl

/-- Concrete case: 10 fires each burning 30 area units burn 300 of
1000 area units. -/
theorem fireBurnedArea_example : fireBurnedArea 1000 30 10 = 300 := rfl

/-- Concrete case: the burned area is capped, 10 fires each burning
30 area units burn all 200 area units, not 300. -/
theorem fireBurnedArea_example_cap : fireBurnedArea 200 30 10 = 200 := rfl

/-! ## Problem 48: Harvest quota from growth

Textbook rule: a sustainable harvest takes only part of what a
population grows. The stock grows by `growth` in a period, and the
harvest quota is the requested take capped at that growth, so the
harvest never takes more than grew and the stock after harvest never
falls below where it started. A request above the growth is cut back
to the growth itself: growth, not demand, sets the quota.
-/

/-- The harvest quota: the `requested` take capped at the period
growth `growth`, so the quota never takes more than grew. -/
def harvestQuota (growth requested : Nat) : Nat :=
  min growth requested

/-- The quota never passes the growth: the harvest takes at most
what grew in the period. -/
theorem harvestQuota_le_growth (growth requested : Nat) :
    harvestQuota growth requested ≤ growth :=
  Nat.min_le_left _ _

/-- The quota never passes the requested take. -/
theorem harvestQuota_le_requested (growth requested : Nat) :
    harvestQuota growth requested ≤ requested :=
  Nat.min_le_right _ _

/-- A request at or below the growth is granted in full: the quota
is exactly the request. -/
theorem harvestQuota_eq_of_le (growth requested : Nat)
    (h : requested ≤ growth) : harvestQuota growth requested = requested := by
  unfold harvestQuota
  omega

/-- With no growth there is no quota: nothing grew, so nothing may
be taken sustainably. -/
theorem harvestQuota_zero_growth (requested : Nat) :
    harvestQuota 0 requested = 0 := by
  simp [harvestQuota]

/-- Stock after harvest: the starting stock plus the period growth,
minus the quota taken. -/
def stockAfterHarvest (stock growth requested : Nat) : Nat :=
  stock + growth - harvestQuota growth requested

/-- The stock after harvest plus the quota recover the stock plus
the growth exactly: the harvest only splits the grown stock between
what is taken and what is left. -/
theorem stockAfterHarvest_add_quota (stock growth requested : Nat) :
    stockAfterHarvest stock growth requested +
      harvestQuota growth requested = stock + growth := by
  have h1 : harvestQuota growth requested ≤ growth :=
    harvestQuota_le_growth growth requested
  unfold stockAfterHarvest
  omega

/-- A sustainable harvest never lowers the stock below where it
started: the quota takes at most the growth. -/
theorem stockAfterHarvest_ge_stock (stock growth requested : Nat) :
    stock ≤ stockAfterHarvest stock growth requested := by
  have h1 : harvestQuota growth requested ≤ growth :=
    harvestQuota_le_growth growth requested
  unfold stockAfterHarvest
  omega

/-- The stock after harvest never passes the stock plus the growth. -/
theorem stockAfterHarvest_le (stock growth requested : Nat) :
    stockAfterHarvest stock growth requested ≤ stock + growth := by
  unfold stockAfterHarvest
  exact Nat.sub_le _ _

/-- With no harvest requested, the stock keeps its whole growth. -/
theorem stockAfterHarvest_no_request (stock growth : Nat) :
    stockAfterHarvest stock growth 0 = stock + growth := by
  simp [stockAfterHarvest, harvestQuota]

/-- Concrete case: growth of 40 with a request of 25 gives a quota
of 25. -/
theorem harvestQuota_example : harvestQuota 40 25 = 25 := rfl

/-- Concrete case: growth of 40 with a request of 60 gives a quota
of 40, cut back to the growth. -/
theorem harvestQuota_example_cap : harvestQuota 40 60 = 40 := rfl

/-- Concrete case: a stock of 100 growing by 40 with a quota of 25
taken leaves 115. -/
theorem stockAfterHarvest_example : stockAfterHarvest 100 40 25 = 115 := rfl

/-! ## Problem 49: Rewilding trophic cascade

Textbook rule: reintroducing a top predator sets off a trophic
cascade. The predators remove herbivores, and with fewer herbivores
eating them, the plants recover: the gain in plants follows the loss
in herbivores. No predators means no cascade, and the plant recovery
is capped at the room the habitat has for plants.
-/

/-- Herbivores removed by reintroduced predators: `predators`
predators each removing `perPredator` herbivores, capped at the
herbivores present. -/
def cascadeHerbivoreLoss (herbivores predators perPredator : Nat) : Nat :=
  min herbivores (predators * perPredator)

/-- The cascade never removes more herbivores than are present. -/
theorem cascadeHerbivoreLoss_le (herbivores predators perPredator : Nat) :
    cascadeHerbivoreLoss herbivores predators perPredator ≤ herbivores :=
  Nat.min_le_left _ _

/-- Herbivores left after the reintroduced predators have acted. -/
def herbivoresAfterRewilding (herbivores predators perPredator : Nat) :
    Nat :=
  herbivores - cascadeHerbivoreLoss herbivores predators perPredator

/-- The herbivores left plus the herbivores removed recover the
herbivores exactly: the cascade only moves herbivores between the
surviving and the removed counts. -/
theorem herbivoresAfterRewilding_add_loss (herbivores predators
    perPredator : Nat) :
    herbivoresAfterRewilding herbivores predators perPredator +
      cascadeHerbivoreLoss herbivores predators perPredator =
        herbivores := by
  have h1 : cascadeHerbivoreLoss herbivores predators perPredator ≤
      herbivores :=
    cascadeHerbivoreLoss_le herbivores predators perPredator
  unfold herbivoresAfterRewilding
  omega

/-- Rewilding never raises the herbivore count. -/
theorem herbivoresAfterRewilding_le (herbivores predators
    perPredator : Nat) :
    herbivoresAfterRewilding herbivores predators perPredator ≤
      herbivores := by
  unfold herbivoresAfterRewilding
  exact Nat.sub_le _ _

/-- With no predators reintroduced there is no cascade: the
herbivores are unchanged. -/
theorem herbivoresAfterRewilding_no_predators (herbivores
    perPredator : Nat) :
    herbivoresAfterRewilding herbivores 0 perPredator = herbivores := by
  simp [herbivoresAfterRewilding, cascadeHerbivoreLoss]

/-- Plants after the cascade: the starting plants `plants` plus
`gainPerLoss` units of plant recovery for each herbivore removed,
capped at the habitat plant capacity `plantCapacity`. -/
def plantsAfterRewilding (plants gainPerLoss loss plantCapacity : Nat) :
    Nat :=
  min plantCapacity (plants + gainPerLoss * loss)

/-- Plant recovery never passes the habitat plant capacity. -/
theorem plantsAfterRewilding_le_capacity (plants gainPerLoss loss
    plantCapacity : Nat) :
    plantsAfterRewilding plants gainPerLoss loss plantCapacity ≤
      plantCapacity :=
  Nat.min_le_left _ _

/-- The cascade never lowers the plant count, provided the plants
started at or below the habitat capacity. -/
theorem plantsAfterRewilding_ge_plants (plants gainPerLoss loss
    plantCapacity : Nat) (h : plants ≤ plantCapacity) :
    plants ≤ plantsAfterRewilding plants gainPerLoss loss
      plantCapacity := by
  unfold plantsAfterRewilding
  omega

/-- With no herbivores removed there is no plant recovery: the
cascade needs the herbivore loss to act. -/
theorem plantsAfterRewilding_no_loss (plants gainPerLoss
    plantCapacity : Nat) (h : plants ≤ plantCapacity) :
    plantsAfterRewilding plants gainPerLoss 0 plantCapacity = plants := by
  unfold plantsAfterRewilding
  omega

/-- Concrete case: 5 reintroduced predators removing 4 herbivores
each remove 20 of 100 herbivores, leaving 80. -/
theorem herbivoresAfterRewilding_example :
    herbivoresAfterRewilding 100 5 4 = 80 := rfl

/-- Concrete case: 50 plants gaining 2 units per herbivore removed,
with 20 herbivores removed, recover to 90 plants. -/
theorem plantsAfterRewilding_example :
    plantsAfterRewilding 50 2 20 200 = 90 := rfl

/-- Concrete case: the recovery is capped, 50 plants gaining 2 units
per herbivore removed with 20 removed reach the capacity of 80, not
90. -/
theorem plantsAfterRewilding_example_cap :
    plantsAfterRewilding 50 2 20 80 = 80 := rfl

/-! ## Problem 50: Carbon stored in restored habitat

Textbook rule: restored habitat stores carbon as it grows back.
Each unit of restored area stores carbon at a fixed rate per year,
so the carbon stored rises with the area restored, with the storage
rate, and with the years since restoration, and no years means no
carbon stored yet. The total is capped at the storage capacity of
the site: a restored habitat cannot store more carbon than the
mature habitat it is growing back into.
-/

/-- Carbon stored in restored habitat: `area` units of restored
area storing `perAreaPerYear` carbon units per area unit per year
for `years` years, capped at the site capacity `siteCapacity`. -/
def carbonStored (area perAreaPerYear years siteCapacity : Nat) : Nat :=
  min siteCapacity (area * perAreaPerYear * years)

/-- Stored carbon never passes the site capacity. -/
theorem carbonStored_le_capacity (area perAreaPerYear years
    siteCapacity : Nat) :
    carbonStored area perAreaPerYear years siteCapacity ≤ siteCapacity :=
  Nat.min_le_left _ _

/-- With no restored area, no carbon is stored. -/
theorem carbonStored_zero_area (perAreaPerYear years siteCapacity : Nat) :
    carbonStored 0 perAreaPerYear years siteCapacity = 0 := by
  simp [carbonStored]

/-- With no years since restoration, no carbon is stored yet,
however large the restored area is. -/
theorem carbonStored_zero_years (area perAreaPerYear siteCapacity : Nat) :
    carbonStored area perAreaPerYear 0 siteCapacity = 0 := by
  simp [carbonStored]

/-- More years never store less carbon at the same area and rate:
the stored carbon is monotone in the years since restoration. -/
theorem carbonStored_mono_years (area perAreaPerYear years₁ years₂
    siteCapacity : Nat) (h : years₁ ≤ years₂) :
    carbonStored area perAreaPerYear years₁ siteCapacity ≤
      carbonStored area perAreaPerYear years₂ siteCapacity := by
  have h1 : area * perAreaPerYear * years₁ ≤
      area * perAreaPerYear * years₂ :=
    Nat.mul_le_mul_left (area * perAreaPerYear) h
  unfold carbonStored
  omega

/-- More restored area never stores less carbon at the same rate
and over the same years. -/
theorem carbonStored_mono_area (area₁ area₂ perAreaPerYear years
    siteCapacity : Nat) (h : area₁ ≤ area₂) :
    carbonStored area₁ perAreaPerYear years siteCapacity ≤
      carbonStored area₂ perAreaPerYear years siteCapacity := by
  have h1 : area₁ * perAreaPerYear * years ≤
      area₂ * perAreaPerYear * years := by
    have h2 : area₁ * perAreaPerYear ≤ area₂ * perAreaPerYear :=
      Nat.mul_le_mul_right perAreaPerYear h
    exact Nat.mul_le_mul_right years h2
  unfold carbonStored
  omega

/-- When the uncapped storage reaches the site capacity, the stored
carbon is exactly the capacity: the habitat is fully stocked. -/
theorem carbonStored_full (area perAreaPerYear years siteCapacity : Nat)
    (h : siteCapacity ≤ area * perAreaPerYear * years) :
    carbonStored area perAreaPerYear years siteCapacity = siteCapacity := by
  unfold carbonStored
  omega

/-- Concrete case: 10 area units storing 3 carbon units per unit
per year store 150 carbon units after 5 years. -/
theorem carbonStored_example : carbonStored 10 3 5 1000 = 150 := rfl

/-- Concrete case: the storage is capped, 10 area units storing 3
per unit per year for 5 years reach the site capacity of 100, not
150. -/
theorem carbonStored_example_cap : carbonStored 10 3 5 100 = 100 := rfl

end Ecology.Core
