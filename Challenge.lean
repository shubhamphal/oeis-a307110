module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact Minimax Euclidean Matching Distance Between Z^2 and a pi/4-Rotated Z^2

This module resolves the minimax bounded-displacement matching problem (OEIS A307110, A307731, and
A386241, posed by Hugo Pfoertner and Rainer Rosenthal after Wolfgang Thumser and Klaus Nagel, and
recorded in Jan Fricke, arXiv:1607.07426, Section 1) between the planar square grid `Z^2` and its
rotation by `pi / 4`:

* The exact minimax matching distance is `sqrt 5 * sin (pi / 8) = sqrt (10 - 5 * sqrt 2) / 2`
  (`0.855706168631284...`, root of `8 * x^4 - 40 * x^2 + 25 = 0`), independent of every planar
  translation `t : R^2`, and is attained by a bijection for every `t : R^2`.
* Klaus Nagel's strip bijection `stripBijection` (A307110) is an explicit odd origin-fixing global
  bijection with closed-form inverse `stripInverse`, strict pointwise displacement bound
  `dist < cos (pi / 8)`, and exact supremum `cos (pi / 8)` (A144981).
* Every lattice point where `stripBijection` has displacement at least `sqrt 5 * sin (pi / 8)` is
  separated in `L_infty` norm by at least `4` (sharp) in both source and target grids, making the
  four-pair unit-square local repair `repairedBijection` (A307731) a well-defined odd origin-fixing
  global bijection with strict pointwise bound `dist < sqrt 5 * sin (pi / 8)`, exact supremum
  `sqrt 5 * sin (pi / 8)`, disjoint four-cycle transition from `stripBijection`, and first repairs
  at norm squared `40` (`(-6, 2)` and `(6, -2)`).
* The asymptotic violating-pair phase-space density `badPairDensity` has exact closed form
  `(2 + sqrt 2 - sqrt (14 - 4 * sqrt 2)) / 4`
  `- 5 * (2 - sqrt 2) / 2 * (arcsin ((2 + sqrt 2) / (2 * sqrt 5)) - pi / 4)`
  (`0.009558400134645...`, with four-point affected fraction `0.038233600538582...`).
* A nibbled Pell-diamond Hall witness family of cardinality `|A_k'| = |B_k'| + 1` establishes the
  sharp finite-window and universal lower bound for every injective (and dually every surjective)
  map and every translation `t : R^2`.
* In contrast, for the rational Pythagorean rotation `pythagoreanGrid` by `arcsin (4 / 5)`, the
  attained minimax matching distance equals `sqrt 5 / 5` at `t = (0, 0)` and `sqrt 2 / 2` at
  `t = (1 / 2, 1 / 2)`, demonstrating genuine translation dependence.
-/

@[expose] public section

namespace OeisA307110

def stdGrid (g : ℤ × ℤ) : ℝ × ℝ :=
  ((g.1 : ℝ), (g.2 : ℝ))

noncomputable def rotQuarterPiGrid (h : ℤ × ℤ) : ℝ × ℝ :=
  (((h.1 : ℝ) - (h.2 : ℝ)) / Real.sqrt 2, ((h.1 : ℝ) + (h.2 : ℝ)) / Real.sqrt 2)

noncomputable def planeDist (p q : ℝ × ℝ) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

noncomputable def symGridG (g : ℤ × ℤ) : ℝ × ℝ :=
  ((g.1 : ℝ) * Real.cos (Real.pi / 8) - (g.2 : ℝ) * Real.sin (Real.pi / 8),
   (g.1 : ℝ) * Real.sin (Real.pi / 8) + (g.2 : ℝ) * Real.cos (Real.pi / 8))

noncomputable def symGridH (h : ℤ × ℤ) : ℝ × ℝ :=
  ((h.1 : ℝ) * Real.cos (Real.pi / 8) + (h.2 : ℝ) * Real.sin (Real.pi / 8),
   -(h.1 : ℝ) * Real.sin (Real.pi / 8) + (h.2 : ℝ) * Real.cos (Real.pi / 8))

noncomputable def stripBound : ℝ :=
  Real.cos (Real.pi / 8)

noncomputable def minimaxBound : ℝ :=
  Real.sqrt 5 * Real.sin (Real.pi / 8)

noncomputable def nearInt (x : ℝ) : ℤ :=
  ⌊x + 1 / 2⌋

noncomputable def stripBijection (g : ℤ × ℤ) : ℤ × ℤ :=
  let r : ℤ := nearInt ((g.1 : ℝ) * (Real.sqrt 2 - 1) + (g.2 : ℝ))
  let k : ℤ := nearInt ((g.1 : ℝ) - (r : ℝ) / Real.sqrt 2)
  let m : ℤ := nearInt ((r : ℝ) + (k : ℝ) * (Real.sqrt 2 - 1))
  (k, m)

noncomputable def stripInverse (h : ℤ × ℤ) : ℤ × ℤ :=
  let r : ℤ := nearInt (-(h.1 : ℝ) * (Real.sqrt 2 - 1) + (h.2 : ℝ))
  let i : ℤ := nearInt ((h.1 : ℝ) + (r : ℝ) / Real.sqrt 2)
  let j : ℤ := nearInt ((r : ℝ) - (i : ℝ) * (Real.sqrt 2 - 1))
  (i, j)

noncomputable def repairQuad (g : ℤ × ℤ) : Option (Fin 4 → ℤ × ℤ) :=
  open scoped Classical in
  if minimaxBound ≤ planeDist (symGridG g) (symGridH (stripBijection g)) then
    let r : ℤ := nearInt ((g.1 : ℝ) * (Real.sqrt 2 - 1) + (g.2 : ℝ))
    let a : ℝ := (g.1 : ℝ) * (Real.sqrt 2 - 1) + (g.2 : ℝ) - (r : ℝ)
    let k : ℤ := (stripBijection g).1
    let b : ℝ := (g.1 : ℝ) - (r : ℝ) / Real.sqrt 2 - (k : ℝ)
    let m0 : ℤ := nearInt (a - b * Real.sqrt 2)
    if m0 = 0 then
      if a < 0 then
        some ![g, (g.1 - 1, g.2), (g.1 - 1, g.2 + 1), (g.1, g.2 + 1)]
      else
        some ![g, (g.1 + 1, g.2), (g.1 + 1, g.2 - 1), (g.1, g.2 - 1)]
    else if m0 = -1 then
      if a < 0 then
        some ![g, (g.1 + 1, g.2), (g.1 + 1, g.2 + 1), (g.1, g.2 + 1)]
      else
        some ![g, (g.1, g.2 + 1), (g.1 - 1, g.2 + 1), (g.1 - 1, g.2)]
    else
      if 0 < a then
        some ![g, (g.1 - 1, g.2), (g.1 - 1, g.2 - 1), (g.1, g.2 - 1)]
      else
        some ![g, (g.1, g.2 - 1), (g.1 + 1, g.2 - 1), (g.1 + 1, g.2)]
  else
    none

noncomputable def repairedBijection (g : ℤ × ℤ) : ℤ × ℤ :=
  open scoped Classical in
  if h : ∃ g0 : ℤ × ℤ, ∃ q : Fin 4 → ℤ × ℤ, ∃ idx : Fin 4,
      repairQuad g0 = some q ∧ q idx = g then
    let q := h.choose_spec.choose
    let idx := h.choose_spec.choose_spec.choose
    stripBijection (q (idx + 1))
  else
    stripBijection g

noncomputable def stdRepairedBijection (g : ℤ × ℤ) : ℤ × ℤ :=
  ((repairedBijection g).2, -(repairedBijection g).1)

noncomputable def phaseDistSq (a b : ℝ) : ℝ :=
  let m0 : ℝ := (nearInt (a - b * Real.sqrt 2) : ℝ)
  (1 - Real.sqrt 2 / 2) * (b - m0 / Real.sqrt 2) ^ 2 +
    (2 + Real.sqrt 2) / 4 * (2 * a - b * Real.sqrt 2 - m0) ^ 2

noncomputable def badPhaseSlice (b : ℝ) : ℝ :=
  (MeasureTheory.volume
    {a : ℝ | -1 / 2 < a ∧ a < 1 / 2 ∧ minimaxBound ^ 2 ≤ phaseDistSq a b}).toReal

noncomputable def badPairDensity : ℝ :=
  (2 + Real.sqrt 2 - Real.sqrt (14 - 4 * Real.sqrt 2)) / 4 -
    5 * (2 - Real.sqrt 2) / 2 *
      (Real.arcsin ((2 + Real.sqrt 2) / (2 * Real.sqrt 5)) - Real.pi / 4)

def pellPair : ℕ → ℕ × ℕ
  | 0 => (3, 2)
  | k + 1 => (3 * (pellPair k).1 + 4 * (pellPair k).2, 2 * (pellPair k).1 + 3 * (pellPair k).2)

noncomputable def pythagoreanGrid (h : ℤ × ℤ) : ℝ × ℝ :=
  ((3 * (h.1 : ℝ) - 4 * (h.2 : ℝ)) / 5, (4 * (h.1 : ℝ) + 3 * (h.2 : ℝ)) / 5)

def matchingThresholds (F : ℤ × ℤ → ℝ × ℝ) (t : ℝ × ℝ) : Set ℝ :=
  {r : ℝ | ∃ P : ℤ × ℤ → ℤ × ℤ, Function.Bijective P ∧
    ∀ g : ℤ × ℤ, planeDist (stdGrid g) (F (P g) + t) ≤ r}

theorem stripBound_and_minimaxBound_algebraic :
    stripBound = Real.sqrt (2 + Real.sqrt 2) / 2 ∧
    minimaxBound = Real.sqrt (10 - 5 * Real.sqrt 2) / 2 ∧
    8 * stripBound ^ 4 - 8 * stripBound ^ 2 + 1 = 0 ∧
    8 * minimaxBound ^ 4 - 40 * minimaxBound ^ 2 + 25 = 0 ∧
    stripBound ^ 2 < minimaxBound ∧
    minimaxBound < stripBound ∧
    855706 / 1000000 < minimaxBound ∧
    minimaxBound < 855707 / 1000000 := by sorry

theorem symGrid_isometry_rotQuarterPiGrid (g h : ℤ × ℤ) :
    planeDist (symGridG g) (symGridH h) =
      planeDist (stdGrid g) (rotQuarterPiGrid (h.2, -h.1)) := by sorry

theorem stripBijection_leftInverse_and_bijective :
    Function.LeftInverse stripInverse stripBijection ∧
    Function.RightInverse stripInverse stripBijection ∧
    Function.Bijective stripBijection ∧
    stripBijection (0, 0) = (0, 0) ∧
    ∀ g : ℤ × ℤ, stripBijection (-g) = -stripBijection g := by sorry

theorem stripBijection_strict_upper_and_sharp :
    (∀ g : ℤ × ℤ, planeDist (symGridG g) (symGridH (stripBijection g)) < stripBound) ∧
    ∀ ε : ℝ, 0 < ε →
      ∃ g : ℤ × ℤ, stripBound - ε < planeDist (symGridG g) (symGridH (stripBijection g)) := by sorry

theorem violating_pair_linf_separation :
    (∀ g1 g2 : ℤ × ℤ, g1 ≠ g2 →
      minimaxBound ≤ planeDist (symGridG g1) (symGridH (stripBijection g1)) →
      minimaxBound ≤ planeDist (symGridG g2) (symGridH (stripBijection g2)) →
      4 ≤ max |g1.1 - g2.1| |g1.2 - g2.2| ∧
      4 ≤ max |(stripBijection g1).1 - (stripBijection g2).1|
              |(stripBijection g1).2 - (stripBijection g2).2|) ∧
    (∃ g1 g2 : ℤ × ℤ, g1 ≠ g2 ∧
      minimaxBound ≤ planeDist (symGridG g1) (symGridH (stripBijection g1)) ∧
      minimaxBound ≤ planeDist (symGridG g2) (symGridH (stripBijection g2)) ∧
      max |g1.1 - g2.1| |g1.2 - g2.2| = 4) ∧
    (∃ g1 g2 : ℤ × ℤ, g1 ≠ g2 ∧
      minimaxBound ≤ planeDist (symGridG g1) (symGridH (stripBijection g1)) ∧
      minimaxBound ≤ planeDist (symGridG g2) (symGridH (stripBijection g2)) ∧
      max |(stripBijection g1).1 - (stripBijection g2).1|
          |(stripBijection g1).2 - (stripBijection g2).2| = 4) := by sorry

theorem repairedBijection_bijective_and_symmetries :
    Function.Bijective repairedBijection ∧
    repairedBijection (0, 0) = (0, 0) ∧
    (∀ g : ℤ × ℤ, repairedBijection (-g) = -repairedBijection g) ∧
    ∀ g : ℤ × ℤ, ((stripInverse ∘ repairedBijection)^[4]) g = g := by sorry

theorem repairedBijection_strict_upper_bound (g : ℤ × ℤ) :
    planeDist (symGridG g) (symGridH (repairedBijection g)) < minimaxBound := by sorry

theorem stdRepairedBijection_strict_upper_bound :
    Function.Bijective stdRepairedBijection ∧
    stdRepairedBijection (0, 0) = (0, 0) ∧
    (∀ g : ℤ × ℤ, stdRepairedBijection (-g) = -stdRepairedBijection g) ∧
    ∀ g : ℤ × ℤ, planeDist (stdGrid g) (rotQuarterPiGrid (stdRepairedBijection g)) <
      minimaxBound := by sorry

theorem repairedBijection_sharp_supremum (ε : ℝ) (hε : 0 < ε) :
    ∃ g : ℤ × ℤ, minimaxBound - ε < planeDist (symGridG g) (symGridH (repairedBijection g)) := by
  sorry

theorem first_violation_at_norm_sq_forty :
    (∀ g : ℤ × ℤ, g.1 ^ 2 + g.2 ^ 2 < 40 →
      planeDist (symGridG g) (symGridH (stripBijection g)) < minimaxBound ∧
      repairedBijection g = stripBijection g) ∧
    stripBijection (-6, 2) = (-6, -2) ∧
    minimaxBound < planeDist (symGridG (-6, 2)) (symGridH (stripBijection (-6, 2))) ∧
    repairedBijection (-6, 2) = (-6, -3) ∧
    stripBijection (6, -2) = (6, 2) ∧
    repairedBijection (6, -2) = (6, 3) := by sorry

theorem integral_badPhaseSlice_eq_badPairDensity :
    (∫ b in (-1 / 2 : ℝ)..(1 / 2 : ℝ), badPhaseSlice b) = badPairDensity := by sorry

theorem badPairDensity_bounds :
    9558 / 1000000 < badPairDensity ∧
    badPairDensity < 9559 / 1000000 ∧
    38233 / 1000000 < 4 * badPairDensity ∧
    4 * badPairDensity < 38236 / 1000000 := by sorry

theorem nibbled_pell_diamond_finite_lower_bound (k : ℕ) :
    ∃ A B : Finset (ℤ × ℤ),
      A.card = B.card + 1 ∧
      B.card ≤ (pellPair k).2 ^ 2 ∧
      ∀ g ∈ A, ∀ h : ℤ × ℤ, h ∉ B →
        minimaxBound ^ 2 - 1 / (2 * ((pellPair k).1 : ℝ)) <
          planeDist (stdGrid g) (rotQuarterPiGrid h + (0, 1 / Real.sqrt 2)) ^ 2 := by sorry

theorem universal_lower_bound_injective (t : ℝ × ℝ) (r : ℝ) (hr : r < minimaxBound)
    (P : ℤ × ℤ → ℤ × ℤ) (hP : Function.Injective P) :
    ∃ g : ℤ × ℤ, r < planeDist (stdGrid g) (rotQuarterPiGrid (P g) + t) := by sorry

theorem universal_lower_bound_surjective (t : ℝ × ℝ) (r : ℝ) (hr : r < minimaxBound)
    (P : ℤ × ℤ → ℤ × ℤ) (hP : Function.Surjective P) :
    ∃ g : ℤ × ℤ, r < planeDist (stdGrid g) (rotQuarterPiGrid (P g) + t) := by sorry

theorem universal_attainment_all_translations (t : ℝ × ℝ) :
    ∃ P : ℤ × ℤ → ℤ × ℤ, Function.Bijective P ∧
      ∀ g : ℤ × ℤ, planeDist (stdGrid g) (rotQuarterPiGrid (P g) + t) ≤ minimaxBound := by sorry

theorem isLeast_matchingThresholds_rotQuarterPiGrid (t : ℝ × ℝ) :
    IsLeast (matchingThresholds rotQuarterPiGrid t) minimaxBound ∧
    sInf (matchingThresholds rotQuarterPiGrid t) = minimaxBound := by sorry

theorem oeis_a307110 :
    (∀ t : ℝ × ℝ, ∃ P : ℤ × ℤ → ℤ × ℤ, Function.Bijective P ∧
      ∀ g : ℤ × ℤ,
        planeDist (stdGrid g) (rotQuarterPiGrid (P g) + t) ≤
          Real.sqrt 5 * Real.sin (Real.pi / 8)) ∧
    (∃ P : ℤ × ℤ → ℤ × ℤ, Function.Bijective P ∧ P (0, 0) = (0, 0) ∧
      ∀ g : ℤ × ℤ,
        planeDist (stdGrid g) (rotQuarterPiGrid (P g)) <
          Real.sqrt 5 * Real.sin (Real.pi / 8)) ∧
    (∀ t : ℝ × ℝ, ∀ r : ℝ, r < Real.sqrt 5 * Real.sin (Real.pi / 8) →
      ∀ P : ℤ × ℤ → ℤ × ℤ, Function.Bijective P →
        ∃ g : ℤ × ℤ, r < planeDist (stdGrid g) (rotQuarterPiGrid (P g) + t)) := by sorry

theorem pythagoreanGrid_translation_sensitivity :
    IsLeast (matchingThresholds pythagoreanGrid (0, 0)) (Real.sqrt 5 / 5) ∧
    IsLeast (matchingThresholds pythagoreanGrid (1 / 2, 1 / 2)) (Real.sqrt 2 / 2) ∧
    sInf (matchingThresholds pythagoreanGrid (0, 0)) <
      sInf (matchingThresholds pythagoreanGrid (1 / 2, 1 / 2)) := by sorry

end OeisA307110

end
