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

/-- Embedding of the standard integer square grid `Z^2` into `R^2`. -/
def stdGrid (g : ℤ × ℤ) : ℝ × ℝ :=
  ((g.1 : ℝ), (g.2 : ℝ))

/-- Embedding of the square grid `Z^2` rotated counter-clockwise by `pi / 4` into `R^2`. -/
noncomputable def rotQuarterPiGrid (h : ℤ × ℤ) : ℝ × ℝ :=
  (((h.1 : ℝ) - (h.2 : ℝ)) / Real.sqrt 2, ((h.1 : ℝ) + (h.2 : ℝ)) / Real.sqrt 2)

/-- Euclidean distance between two points in `R^2`. -/
noncomputable def planeDist (p q : ℝ × ℝ) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

/-- Source square grid rotated by `+pi / 8` (symmetric OEIS A307110/A307731 coordinate frame). -/
noncomputable def symGridG (g : ℤ × ℤ) : ℝ × ℝ :=
  ((g.1 : ℝ) * Real.cos (Real.pi / 8) - (g.2 : ℝ) * Real.sin (Real.pi / 8),
   (g.1 : ℝ) * Real.sin (Real.pi / 8) + (g.2 : ℝ) * Real.cos (Real.pi / 8))

/-- Target square grid rotated by `-pi / 8` (symmetric OEIS A307110/A307731 coordinate frame). -/
noncomputable def symGridH (h : ℤ × ℤ) : ℝ × ℝ :=
  ((h.1 : ℝ) * Real.cos (Real.pi / 8) + (h.2 : ℝ) * Real.sin (Real.pi / 8),
   -(h.1 : ℝ) * Real.sin (Real.pi / 8) + (h.2 : ℝ) * Real.cos (Real.pi / 8))

/-- Sharp supremum displacement `cos (pi / 8)` of the strip bijection (OEIS A307110, A144981). -/
noncomputable def stripBound : ℝ :=
  Real.cos (Real.pi / 8)

/-- Exact minimax Euclidean matching distance `sqrt 5 * sin (pi / 8)` (OEIS A386241). -/
noncomputable def minimaxBound : ℝ :=
  Real.sqrt 5 * Real.sin (Real.pi / 8)

/-- Nearest-integer rounding `floor (x + 1 / 2)`. -/
noncomputable def nearInt (x : ℝ) : ℤ :=
  ⌊x + 1 / 2⌋

/-- Explicit strip bijection `Z^2 -> Z^2` of Nagel, Pfoertner, and Rosenthal (OEIS A307110). -/
noncomputable def stripBijection (g : ℤ × ℤ) : ℤ × ℤ :=
  let r : ℤ := nearInt ((g.1 : ℝ) * (Real.sqrt 2 - 1) + (g.2 : ℝ))
  let k : ℤ := nearInt ((g.1 : ℝ) - (r : ℝ) / Real.sqrt 2)
  let m : ℤ := nearInt ((r : ℝ) + (k : ℝ) * (Real.sqrt 2 - 1))
  (k, m)

/-- Closed-form inverse `Z^2 -> Z^2` of `stripBijection`. -/
noncomputable def stripInverse (h : ℤ × ℤ) : ℤ × ℤ :=
  let r : ℤ := nearInt (-(h.1 : ℝ) * (Real.sqrt 2 - 1) + (h.2 : ℝ))
  let i : ℤ := nearInt ((h.1 : ℝ) + (r : ℝ) / Real.sqrt 2)
  let j : ℤ := nearInt ((r : ℝ) - (i : ℝ) * (Real.sqrt 2 - 1))
  (i, j)

/-- Oriented unit-square four-tuple attached to a violating lattice point `g` of `stripBijection`,
ordered so advancing `Fin 4` by `1` reduces every pair distance strictly below `minimaxBound`. -/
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

/-- Four-pair locally repaired bijection `Z^2 -> Z^2` in the symmetric frame (OEIS A307731). -/
noncomputable def repairedBijection (g : ℤ × ℤ) : ℤ × ℤ :=
  open scoped Classical in
  if h : ∃ g0 : ℤ × ℤ, ∃ q : Fin 4 → ℤ × ℤ, ∃ idx : Fin 4,
      repairQuad g0 = some q ∧ q idx = g then
    let q := h.choose_spec.choose
    let idx := h.choose_spec.choose_spec.choose
    stripBijection (q (idx + 1))
  else
    stripBijection g

/-- Four-pair locally repaired bijection `Z^2 -> Z^2` mapping `stdGrid` to `rotQuarterPiGrid`. -/
noncomputable def stdRepairedBijection (g : ℤ × ℤ) : ℤ × ℤ :=
  ((repairedBijection g).2, -(repairedBijection g).1)

/-- Squared displacement of `stripBijection` as a function of the strip phases
`a, b in (-1/2, 1/2)`. -/
noncomputable def phaseDistSq (a b : ℝ) : ℝ :=
  let m0 : ℝ := (nearInt (a - b * Real.sqrt 2) : ℝ)
  (1 - Real.sqrt 2 / 2) * (b - m0 / Real.sqrt 2) ^ 2 +
    (2 + Real.sqrt 2) / 4 * (2 * a - b * Real.sqrt 2 - m0) ^ 2

/-- One-dimensional Lebesgue measure of the violating vertical phase fiber at `b in (-1/2, 1/2)`. -/
noncomputable def badPhaseSlice (b : ℝ) : ℝ :=
  (MeasureTheory.volume
    {a : ℝ | -1 / 2 < a ∧ a < 1 / 2 ∧ minimaxBound ^ 2 ≤ phaseDistSq a b}).toReal

/-- Closed-form asymptotic phase-space density of violating pairs of `stripBijection`. -/
noncomputable def badPairDensity : ℝ :=
  (2 + Real.sqrt 2 - Real.sqrt (14 - 4 * Real.sqrt 2)) / 4 -
    5 * (2 - Real.sqrt 2) / 2 *
      (Real.arcsin ((2 + Real.sqrt 2) / (2 * Real.sqrt 5)) - Real.pi / 4)

/-- Even-index positive Pell pairs `(p_k, q_k)` solving `p_k^2 - 2 * q_k^2 = 1`, from `(3, 2)`. -/
def pellPair : ℕ → ℕ × ℕ
  | 0 => (3, 2)
  | k + 1 => (3 * (pellPair k).1 + 4 * (pellPair k).2, 2 * (pellPair k).1 + 3 * (pellPair k).2)

/-- Square grid `Z^2` rotated by the rational Pythagorean angle `arcsin (4 / 5)`. -/
noncomputable def pythagoreanGrid (h : ℤ × ℤ) : ℝ × ℝ :=
  ((3 * (h.1 : ℝ) - 4 * (h.2 : ℝ)) / 5, (4 * (h.1 : ℝ) + 3 * (h.2 : ℝ)) / 5)

/-- Set of uniform displacement bounds achievable by bijections from `stdGrid` to `F + t`. -/
def matchingThresholds (F : ℤ × ℤ → ℝ × ℝ) (t : ℝ × ℝ) : Set ℝ :=
  {r : ℝ | ∃ P : ℤ × ℤ → ℤ × ℤ, Function.Bijective P ∧
    ∀ g : ℤ × ℤ, planeDist (stdGrid g) (F (P g) + t) ≤ r}

/-! ### Section 1. Algebraic and Trigonometric Identities for `pi / 8` -/

private lemma sq_sqrt_two : Real.sqrt 2 ^ 2 = 2 :=
  Real.sq_sqrt (by norm_num1)

private lemma sqrt_two_pos : 0 < Real.sqrt 2 :=
  Real.sqrt_pos.mpr (by norm_num1)

private lemma sqrt_two_ne_zero : Real.sqrt 2 ≠ 0 :=
  ne_of_gt sqrt_two_pos

private lemma sqrt_two_bounds : (14142135 : ℝ) / 10000000 < Real.sqrt 2 ∧
    Real.sqrt 2 < 14142136 / 10000000 := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14142135 / 10000000)]
    exact Real.sqrt_lt_sqrt (by norm_num1) (by norm_num1)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14142136 / 10000000)]
    exact Real.sqrt_lt_sqrt (by norm_num1) (by norm_num1)

private lemma sqrt_five_bounds : (2236067 : ℝ) / 1000000 < Real.sqrt 5 ∧
    Real.sqrt 5 < 2236068 / 1000000 := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2236067 / 1000000)]
    exact Real.sqrt_lt_sqrt (by norm_num1) (by norm_num1)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2236068 / 1000000)]
    exact Real.sqrt_lt_sqrt (by norm_num1) (by norm_num1)

private lemma cos_pi_div_eight_pos : 0 < Real.cos (Real.pi / 8) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma sin_pi_div_eight_pos : 0 < Real.sin (Real.pi / 8) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

private lemma cos_pi_div_eight_sq : Real.cos (Real.pi / 8) ^ 2 = (2 + Real.sqrt 2) / 4 := by
  have h := Real.cos_two_mul (Real.pi / 8)
  rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four] at h
  linarith

private lemma sin_pi_div_eight_sq : Real.sin (Real.pi / 8) ^ 2 = (2 - Real.sqrt 2) / 4 := by
  have h := Real.sin_sq_add_cos_sq (Real.pi / 8)
  rw [cos_pi_div_eight_sq] at h
  linarith

private lemma cos_mul_sin_pi_div_eight :
    Real.cos (Real.pi / 8) * Real.sin (Real.pi / 8) = Real.sqrt 2 / 4 := by
  have h := Real.sin_two_mul (Real.pi / 8)
  rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.sin_pi_div_four] at h
  linarith

private lemma sin_eq_tan_mul_cos :
    Real.sin (Real.pi / 8) = (Real.sqrt 2 - 1) * Real.cos (Real.pi / 8) := by
  have hc : Real.cos (Real.pi / 8) ≠ 0 := ne_of_gt cos_pi_div_eight_pos
  apply mul_left_cancel₀ hc
  calc Real.cos (Real.pi / 8) * Real.sin (Real.pi / 8)
      = Real.sqrt 2 / 4 := cos_mul_sin_pi_div_eight
    _ = (Real.sqrt 2 - 1) * ((2 + Real.sqrt 2) / 4) := by
          linear_combination -((1 : ℝ) / 4) * sq_sqrt_two
    _ = Real.cos (Real.pi / 8) * ((Real.sqrt 2 - 1) * Real.cos (Real.pi / 8)) := by
        rw [← cos_pi_div_eight_sq]; ring1

private lemma cos_eq_cot_mul_sin :
    Real.cos (Real.pi / 8) = (Real.sqrt 2 + 1) * Real.sin (Real.pi / 8) := by
  rw [sin_eq_tan_mul_cos]
  linear_combination -Real.cos (Real.pi / 8) * sq_sqrt_two

private lemma cos_pi_div_eight_eq :
    Real.cos (Real.pi / 8) = Real.sqrt (2 + Real.sqrt 2) / 2 := by
  have hpos : 0 ≤ Real.sqrt (2 + Real.sqrt 2) / 2 := by positivity
  rw [← Real.sqrt_sq (le_of_lt cos_pi_div_eight_pos), ← Real.sqrt_sq hpos]
  congr 1
  rw [cos_pi_div_eight_sq, div_pow, Real.sq_sqrt (by linarith [sqrt_two_pos])]
  norm_num

private lemma sin_pi_div_eight_eq :
    Real.sin (Real.pi / 8) = Real.sqrt (2 - Real.sqrt 2) / 2 := by
  have h2 : 0 ≤ 2 - Real.sqrt 2 := by linarith only [sqrt_two_bounds.2]
  have hpos : 0 ≤ Real.sqrt (2 - Real.sqrt 2) / 2 := by positivity
  rw [← Real.sqrt_sq (le_of_lt sin_pi_div_eight_pos), ← Real.sqrt_sq hpos]
  congr 1
  rw [sin_pi_div_eight_sq, div_pow, Real.sq_sqrt h2]
  norm_num

private lemma stripBound_pos : 0 < stripBound := cos_pi_div_eight_pos

private lemma stripBound_sq : stripBound ^ 2 = (2 + Real.sqrt 2) / 4 := cos_pi_div_eight_sq

private lemma minimaxBound_pos : 0 < minimaxBound := by
  unfold minimaxBound
  exact mul_pos (Real.sqrt_pos.mpr (by norm_num1)) sin_pi_div_eight_pos

private lemma div_sqrt_two_one : (1 : ℝ) / Real.sqrt 2 = Real.sqrt 2 / 2 := by
  rw [div_eq_iff sqrt_two_ne_zero]; linear_combination -(1 / 2 : ℝ) * sq_sqrt_two

private lemma minimaxBound_sq : minimaxBound ^ 2 = (10 - 5 * Real.sqrt 2) / 4 := by
  unfold minimaxBound
  rw [mul_pow, Real.sq_sqrt (by norm_num1), sin_pi_div_eight_sq]
  ring1

private lemma eq_nn {e : ℝ} (k : ℝ) (hk : 0 ≤ k) (he : e = k) : 0 ≤ e :=
  he.symm ▸ hk

private lemma lin_lt1 {x y a b : ℝ} (h : a < b) (w : ℝ) (hw : 0 < w)
    (hc : 0 ≤ y - x - w * (b - a)) : x < y :=
  sub_pos.mp (by
    simpa only [sub_add_cancel] using add_pos_of_nonneg_of_pos hc (mul_pos hw (sub_pos.mpr h)))

private lemma lin_le1 {x y a b : ℝ} (h : a ≤ b) (w : ℝ) (hw : 0 ≤ w)
    (hc : 0 ≤ y - x - w * (b - a)) : x ≤ y :=
  sub_nonneg.mp (by
    simpa only [sub_add_cancel] using add_nonneg hc (mul_nonneg hw (sub_nonneg.mpr h)))

private lemma lin_lt2 {x y a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ ≤ b₂)
    (w₁ w₂ : ℝ) (hw₁ : 0 < w₁) (hw₂ : 0 ≤ w₂)
    (hc : 0 ≤ y - x - w₁ * (b₁ - a₁) - w₂ * (b₂ - a₂)) : x < y :=
  sub_pos.mp (by
    have h := add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos hc (mul_pos hw₁ (sub_pos.mpr h₁)))
      (mul_nonneg hw₂ (sub_nonneg.mpr h₂))
    have he : y - x - w₁ * (b₁ - a₁) - w₂ * (b₂ - a₂) + w₁ * (b₁ - a₁) + w₂ * (b₂ - a₂) =
        y - x := by ring1
    rwa [he] at h)

private lemma lin_le2 {x y a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    (w₁ w₂ : ℝ) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hc : 0 ≤ y - x - w₁ * (b₁ - a₁) - w₂ * (b₂ - a₂)) : x ≤ y :=
  sub_nonneg.mp (by
    have h := add_nonneg (add_nonneg hc (mul_nonneg hw₁ (sub_nonneg.mpr h₁)))
      (mul_nonneg hw₂ (sub_nonneg.mpr h₂))
    have he : y - x - w₁ * (b₁ - a₁) - w₂ * (b₂ - a₂) + w₁ * (b₁ - a₁) + w₂ * (b₂ - a₂) =
        y - x := by ring1
    rwa [he] at h)

private lemma lin_lt3 {x y a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃)
    (w₁ w₂ w₃ : ℝ) (hw₁ : 0 < w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃)
    (hc : 0 ≤ y - x - w₁ * (b₁ - a₁) - w₂ * (b₂ - a₂) - w₃ * (b₃ - a₃)) : x < y :=
  sub_pos.mp (by
    have h := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos hc (mul_pos hw₁ (sub_pos.mpr h₁)))
      (mul_nonneg hw₂ (sub_nonneg.mpr h₂))) (mul_nonneg hw₃ (sub_nonneg.mpr h₃))
    have he : y - x - w₁ * (b₁ - a₁) - w₂ * (b₂ - a₂) - w₃ * (b₃ - a₃) +
        w₁ * (b₁ - a₁) + w₂ * (b₂ - a₂) + w₃ * (b₃ - a₃) = y - x := by ring1
    rwa [he] at h)

private lemma s2l_lt {x y : ℝ} (q : ℝ) (hq : 0 < q)
    (hc : 0 ≤ y - x - q * (Real.sqrt 2 - 14142135 / 10000000)) : x < y :=
  lin_lt1 sqrt_two_bounds.1 q hq hc

private lemma s2u_lt {x y : ℝ} (q : ℝ) (hq : 0 < q)
    (hc : 0 ≤ y - x - q * (14142136 / 10000000 - Real.sqrt 2)) : x < y :=
  lin_lt1 sqrt_two_bounds.2 q hq hc

private lemma sq_lt_of_bounds {u v : ℝ} (h1 : -v < u) (h2 : u < v) : u ^ 2 < v ^ 2 :=
  sq_lt_sq.mpr (by
    have hv : 0 < v :=
      lin_lt2 h1 h2.le (1 / 2) (1 / 2) (by norm_num1) (by norm_num1) (le_of_eq (by ring1))
    rw [abs_of_pos hv]
    exact abs_lt.mpr ⟨h1, h2⟩)

private lemma sq_le_of_bounds {u v : ℝ} (h1 : -v ≤ u) (h2 : u ≤ v) : u ^ 2 ≤ v ^ 2 :=
  sq_le_sq.mpr (by
    have hv : 0 ≤ v :=
      lin_le2 h1 h2 (1 / 2) (1 / 2) (by norm_num1) (by norm_num1) (le_of_eq (by ring1))
    rw [abs_of_nonneg hv]
    exact abs_le.mpr ⟨h1, h2⟩)

private lemma planeDist_nonneg (p q : ℝ × ℝ) : 0 ≤ planeDist p q :=
  Real.sqrt_nonneg _

private lemma planeDist_sq (p q : ℝ × ℝ) :
    planeDist p q ^ 2 = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma planeDist_lt_iff {p q : ℝ × ℝ} {r : ℝ} (hr : 0 ≤ r) :
    planeDist p q < r ↔ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 < r ^ 2 := by
  unfold planeDist
  exact
    ⟨fun h => by
      have h1 : Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) < Real.sqrt (r ^ 2) := by
        rwa [Real.sqrt_sq hr]
      exact (Real.sqrt_lt_sqrt_iff (by positivity)).mp h1,
     fun h => by
      rw [← Real.sqrt_sq hr]
      exact Real.sqrt_lt_sqrt (by positivity) h⟩

private lemma planeDist_le_iff {p q : ℝ × ℝ} {r : ℝ} (hr : 0 ≤ r) :
    planeDist p q ≤ r ↔ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ r ^ 2 := by
  unfold planeDist
  exact ⟨fun h => by
      have h1 : Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) ≤ Real.sqrt (r ^ 2) := by
        rwa [Real.sqrt_sq hr]
      exact (Real.sqrt_le_sqrt_iff (by positivity)).mp h1,
    fun h => by
      rw [← Real.sqrt_sq hr]
      exact Real.sqrt_le_sqrt h⟩

private lemma le_planeDist_iff {p q : ℝ × ℝ} {r : ℝ} (hr : 0 ≤ r) :
    r ≤ planeDist p q ↔ r ^ 2 ≤ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
  rw [← not_lt, ← not_lt, planeDist_lt_iff hr]

private lemma planeDist_triangle (p q w : ℝ × ℝ) :
    planeDist p w ≤ planeDist p q + planeDist q w := by
  have hpq := planeDist_nonneg p q
  have hqw := planeDist_nonneg q w
  rw [planeDist_le_iff (by positivity)]
  have hcs : ((p.1 - q.1) * (q.1 - w.1) + (p.2 - q.2) * (q.2 - w.2)) ^ 2 ≤
      (planeDist p q * planeDist q w) ^ 2 := by
    rw [mul_pow, planeDist_sq, planeDist_sq]
    linarith [sq_nonneg ((p.1 - q.1) * (q.2 - w.2) - (p.2 - q.2) * (q.1 - w.1))]
  have hmul : (p.1 - q.1) * (q.1 - w.1) + (p.2 - q.2) * (q.2 - w.2) ≤
      planeDist p q * planeDist q w :=
    le_trans (le_abs_self _) ((sq_le_sq.mp hcs).trans_eq (abs_of_nonneg (mul_nonneg hpq hqw)))
  linarith [planeDist_sq p q, planeDist_sq q w]

/-- Exact radical identities, quartic minimal-polynomial equations, strict ordering
`cos(pi/8)^2 < sqrt 5 * sin(pi/8) < cos(pi/8)`, and six-digit enclosure for `stripBound` and
`minimaxBound` (OEIS A144981, A386241). -/
theorem stripBound_and_minimaxBound_algebraic :
    stripBound = Real.sqrt (2 + Real.sqrt 2) / 2 ∧
    minimaxBound = Real.sqrt (10 - 5 * Real.sqrt 2) / 2 ∧
    8 * stripBound ^ 4 - 8 * stripBound ^ 2 + 1 = 0 ∧
    8 * minimaxBound ^ 4 - 40 * minimaxBound ^ 2 + 25 = 0 ∧
    stripBound ^ 2 < minimaxBound ∧
    minimaxBound < stripBound ∧
    855706 / 1000000 < minimaxBound ∧
    minimaxBound < 855707 / 1000000 := by
  have hq1 : stripBound ^ 2 = (2 + Real.sqrt 2) / 4 := stripBound_sq
  have hq2 : minimaxBound ^ 2 = (10 - 5 * Real.sqrt 2) / 4 := minimaxBound_sq
  refine ⟨cos_pi_div_eight_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hnn : 0 ≤ 10 - 5 * Real.sqrt 2 := by linarith only [sqrt_two_bounds.2]
    have hrhs : 0 ≤ Real.sqrt (10 - 5 * Real.sqrt 2) / 2 := by positivity
    rw [← Real.sqrt_sq (le_of_lt minimaxBound_pos), ← Real.sqrt_sq hrhs]
    congr 1
    rw [hq2, div_pow, Real.sq_sqrt hnn]
    norm_num
  · have h4 : stripBound ^ 4 = (stripBound ^ 2) ^ 2 := by ring1
    rw [h4, hq1]; linear_combination ((1 : ℝ) / 2) * sq_sqrt_two
  · have h4 : minimaxBound ^ 4 = (minimaxBound ^ 2) ^ 2 := by ring1
    rw [h4, hq2]; linear_combination ((25 : ℝ) / 2) * sq_sqrt_two
  · have hlt : (stripBound ^ 2) ^ 2 < minimaxBound ^ 2 := by
      have hsq' : ((2 + Real.sqrt 2) / 4) ^ 2 = (6 + 4 * Real.sqrt 2) / 16 := by
        linear_combination ((1 : ℝ) / 16) * sq_sqrt_two
      rw [hq1, hq2, hsq']; linarith [sqrt_two_bounds.2]
    exact (sq_lt_sq₀ (sq_nonneg stripBound) (le_of_lt minimaxBound_pos)).mp hlt
  · exact (sq_lt_sq₀ (le_of_lt minimaxBound_pos) (le_of_lt stripBound_pos)).mp
      (by rw [hq1, hq2]; linarith [sqrt_two_bounds.1])
  · exact (sq_lt_sq₀ (by norm_num1) (le_of_lt minimaxBound_pos)).mp
      (by rw [hq2]; linarith [sqrt_two_bounds.2])
  · exact (sq_lt_sq₀ (le_of_lt minimaxBound_pos) (by norm_num1)).mp
      (by rw [hq2]; linarith [sqrt_two_bounds.1])

private lemma sqrt_two_pows :
    Real.sqrt 2 ^ 2 = 2 ∧ Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 ∧
    Real.sqrt 2 ^ 4 = 4 ∧ Real.sqrt 2 ^ 5 = 4 * Real.sqrt 2 := by
  have h2 := sq_sqrt_two
  have h3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, h2]
  have h4 : Real.sqrt 2 ^ 4 = 4 := by rw [pow_succ, h3, mul_assoc, ← sq, h2]; norm_num
  have h5 : Real.sqrt 2 ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, h4]
  exact ⟨h2, h3, h4, h5⟩

/-- Exact Euclidean isometry between the symmetric `(-pi / 8, pi / 8)` grids `(symGridG, symGridH)`
and the standard `(0, pi / 4)` frame `(stdGrid, rotQuarterPiGrid)` via `(k, m) -> (m, -k)`. -/
theorem symGrid_isometry_rotQuarterPiGrid (g h : ℤ × ℤ) :
    planeDist (symGridG g) (symGridH h) =
      planeDist (stdGrid g) (rotQuarterPiGrid (h.2, -h.1)) := by
  unfold planeDist symGridG symGridH stdGrid rotQuarterPiGrid
  congr 1
  simp only [Int.cast_neg, sin_eq_tan_mul_cos]
  have h1 : (((g.1 : ℝ) * Real.cos (Real.pi / 8) -
        (g.2 : ℝ) * ((Real.sqrt 2 - 1) * Real.cos (Real.pi / 8)) -
        ((h.1 : ℝ) * Real.cos (Real.pi / 8) +
          (h.2 : ℝ) * ((Real.sqrt 2 - 1) * Real.cos (Real.pi / 8)))) ^ 2 +
      ((g.1 : ℝ) * ((Real.sqrt 2 - 1) * Real.cos (Real.pi / 8)) +
        (g.2 : ℝ) * Real.cos (Real.pi / 8) -
        (-(h.1 : ℝ) * ((Real.sqrt 2 - 1) * Real.cos (Real.pi / 8)) +
          (h.2 : ℝ) * Real.cos (Real.pi / 8))) ^ 2) =
      Real.cos (Real.pi / 8) ^ 2 *
        (((g.1 : ℝ) - (h.1 : ℝ) - ((g.2 : ℝ) + (h.2 : ℝ)) * (Real.sqrt 2 - 1)) ^ 2 +
          (((g.1 : ℝ) + (h.1 : ℝ)) * (Real.sqrt 2 - 1) + (g.2 : ℝ) - (h.2 : ℝ)) ^ 2) := by ring1
  rw [h1, cos_pi_div_eight_sq]
  set s : ℝ := Real.sqrt 2
  have hs : s ^ 2 = 2 := sq_sqrt_two
  have hs0 : s ≠ 0 := sqrt_two_ne_zero
  set cr : ℝ := -(g.1 : ℝ) * (h.1 : ℝ) - (g.1 : ℝ) * (h.2 : ℝ) +
    (g.2 : ℝ) * (h.1 : ℝ) - (g.2 : ℝ) * (h.2 : ℝ)
  set sq4 : ℝ := (g.1 : ℝ) ^ 2 + (g.2 : ℝ) ^ 2 + (h.1 : ℝ) ^ 2 + (h.2 : ℝ) ^ 2
  have hL : (2 + s) / 4 *
      (((g.1 : ℝ) - (h.1 : ℝ) - ((g.2 : ℝ) + (h.2 : ℝ)) * (s - 1)) ^ 2 +
        (((g.1 : ℝ) + (h.1 : ℝ)) * (s - 1) + (g.2 : ℝ) - (h.2 : ℝ)) ^ 2) =
      sq4 + s * cr := by
    have hq : ((g.1 : ℝ) - (h.1 : ℝ) - ((g.2 : ℝ) + (h.2 : ℝ)) * (s - 1)) ^ 2 +
        (((g.1 : ℝ) + (h.1 : ℝ)) * (s - 1) + (g.2 : ℝ) - (h.2 : ℝ)) ^ 2 =
        (4 - 2 * s) * sq4 + (4 * s - 4) * cr := by
      dsimp only [sq4, cr]
      linear_combination ((g.1 : ℝ) ^ 2 + (g.2 : ℝ) ^ 2 + (h.1 : ℝ) ^ 2 + (h.2 : ℝ) ^ 2 +
        2 * (g.1 : ℝ) * (h.1 : ℝ) + 2 * (g.2 : ℝ) * (h.2 : ℝ)) * hs
    rw [hq]
    have hc1 : (2 + s) / 4 * (4 - 2 * s) = 1 := by linear_combination -1 / 2 * hs
    have hc2 : (2 + s) / 4 * (4 * s - 4) = s := by linear_combination hs
    linear_combination sq4 * hc1 + cr * hc2
  rw [hL]
  have hR : ((g.1 : ℝ) - ((h.2 : ℝ) - -(h.1 : ℝ)) / s) ^ 2 +
      ((g.2 : ℝ) - ((h.2 : ℝ) + -(h.1 : ℝ)) / s) ^ 2 = sq4 + s * cr := by
    field_simp [hs0]
    dsimp only [sq4, cr]
    linear_combination (-((h.1 : ℝ) ^ 2 + (h.2 : ℝ) ^ 2 +
      s * (-(g.1 : ℝ) * (h.1 : ℝ) - (g.1 : ℝ) * (h.2 : ℝ) +
        (g.2 : ℝ) * (h.1 : ℝ) - (g.2 : ℝ) * (h.2 : ℝ)))) * hs
  rw [hR]

/-! ### Section 2. Irrationality of `sqrt 2` and Strict Half-Integer Avoidance -/

private lemma int_sq_ne_two_mul_sq {p q : ℤ} (hq : q ≠ 0) : p ^ 2 ≠ 2 * q ^ 2 := by
  suffices ∀ n : ℕ, ∀ a b : ℤ, b.natAbs = n → b ≠ 0 → a ^ 2 ≠ 2 * b ^ 2 from
    this q.natAbs p q rfl hq
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b hbn hb heq
    have haeven : 2 ∣ a := by
      have h2 : (a ^ 2) % 2 = 0 := by omega
      rcases Int.emod_two_eq_zero_or_one a with h0 | h1
      · exact Int.dvd_of_emod_eq_zero h0
      · have : (a * a) % 2 = 1 := by rw [Int.mul_emod, h1]; norm_num
        rw [sq] at h2; omega
    rcases haeven with ⟨a', rfl⟩
    have hbeq : b ^ 2 = 2 * a' ^ 2 := by linarith
    have ha'0 : a' ≠ 0 := by
      intro h0; simp only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, sq_eq_zero_iff] at hbeq
      exact hb hbeq
    have hlt : a'.natAbs < n := by
      have h1 : (b.natAbs : ℤ) ^ 2 = 2 * (a'.natAbs : ℤ) ^ 2 := by
        simpa only [Int.natCast_natAbs, sq_abs] using hbeq
      have h2 : (0 : ℤ) < (a'.natAbs : ℤ) := by exact_mod_cast Int.natAbs_pos.mpr ha'0
      have hltz : (a'.natAbs : ℤ) < (b.natAbs : ℤ) := by
        by_contra hge; push Not at hge
        have hsq := pow_le_pow_left₀ (Int.natCast_nonneg b.natAbs) hge 2
        have hpos : 0 < (a'.natAbs : ℤ) ^ 2 := sq_pos_of_pos h2
        omega
      rw [← hbn]; exact_mod_cast hltz
    exact ih a'.natAbs hlt b a' rfl ha'0 hbeq

private lemma int_add_int_mul_sqrt_two_ne_half (u v : ℤ) :
    (u : ℝ) + (v : ℝ) * Real.sqrt 2 ≠ 1 / 2 := by
  intro h
  have h1 : (2 * (v : ℝ)) * Real.sqrt 2 = 1 - 2 * (u : ℝ) := by linarith
  have hsq : (1 - 2 * (u : ℝ)) ^ 2 = 2 * (2 * (v : ℝ)) ^ 2 := by
    rw [← h1, mul_pow, sq_sqrt_two]; ring1
  have hcast : (((1 - 2 * u : ℤ) ^ 2 : ℤ) : ℝ) = ((2 * (2 * v) ^ 2 : ℤ) : ℝ) := by
    push_cast; exact hsq
  have hint : (1 - 2 * u) ^ 2 = 2 * (2 * v) ^ 2 := Int.cast_injective hcast
  by_cases hv : v = 0
  · subst hv
    have : 1 - 2 * u = 0 := sq_eq_zero_iff.mp (by linarith)
    omega
  · exact int_sq_ne_two_mul_sq (mul_ne_zero (by norm_num1) hv) hint

private lemma int_add_half_mul_sqrt_two_ne_half (u v : ℤ) :
    (u : ℝ) + (v : ℝ) / Real.sqrt 2 ≠ 1 / 2 := by
  intro h
  have h1 : (v : ℝ) * Real.sqrt 2 = 1 - 2 * (u : ℝ) := by
    have : (v : ℝ) / Real.sqrt 2 = (v : ℝ) * Real.sqrt 2 / 2 := by
      field_simp [sqrt_two_ne_zero]; rw [sq_sqrt_two]
    linarith
  have hcast : (((1 - 2 * u : ℤ) ^ 2 : ℤ) : ℝ) = ((2 * v ^ 2 : ℤ) : ℝ) := by
    push_cast; rw [← h1, mul_pow, sq_sqrt_two]; ring1
  have hint := Int.cast_injective hcast
  by_cases hv : v = 0
  · subst hv
    have : 1 - 2 * u = 0 := sq_eq_zero_iff.mp (by linarith)
    omega
  · exact int_sq_ne_two_mul_sq hv hint

private lemma nearInt_le (x : ℝ) : -1 / 2 ≤ x - (nearInt x : ℝ) := by
  unfold nearInt
  have h := Int.floor_le (x + 1 / 2)
  linarith

private lemma nearInt_lt (x : ℝ) : x - (nearInt x : ℝ) < 1 / 2 := by
  unfold nearInt
  have h := Int.lt_floor_add_one (x + 1 / 2)
  linarith

private lemma nearInt_eq_iff {x : ℝ} {n : ℤ} :
    nearInt x = n ↔ -1 / 2 ≤ x - (n : ℝ) ∧ x - (n : ℝ) < 1 / 2 := by
  unfold nearInt
  rw [Int.floor_eq_iff]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma nearInt_strict_of_ne_half {x : ℝ} (hne : ∀ n : ℤ, x - (n : ℝ) ≠ -1 / 2) :
    -1 / 2 < x - (nearInt x : ℝ) ∧ x - (nearInt x : ℝ) < 1 / 2 :=
  ⟨lt_of_le_of_ne (nearInt_le x) (Ne.symm (hne (nearInt x))), nearInt_lt x⟩

private lemma nearInt_neg_of_strict {x : ℝ} (hgt : -1 / 2 < x - (nearInt x : ℝ)) :
    nearInt (-x) = -nearInt x := by
  rw [nearInt_eq_iff]
  push_cast
  exact ⟨by linarith [nearInt_lt x], by linarith⟩

private lemma ne_half_lin_t8 (i j n : ℤ) :
    (i : ℝ) * (Real.sqrt 2 - 1) + (j : ℝ) - (n : ℝ) ≠ -1 / 2 := by
  intro h
  apply int_add_int_mul_sqrt_two_ne_half (n + i - j) (-i)
  push_cast; linarith

private lemma ne_half_div_sqrt2 (i r n : ℤ) :
    (i : ℝ) - (r : ℝ) / Real.sqrt 2 - (n : ℝ) ≠ -1 / 2 := by
  intro h
  apply int_add_half_mul_sqrt_two_ne_half (n - i) r
  push_cast; linarith

/-! ### Section 3. The Strip Bijection (OEIS A307110): Bijectivity, Phase Law, and Sharp Bound -/

private noncomputable def stripIdx (g : ℤ × ℤ) : ℤ :=
  nearInt ((g.1 : ℝ) * (Real.sqrt 2 - 1) + (g.2 : ℝ))

private noncomputable def phaseA (g : ℤ × ℤ) : ℝ :=
  (g.1 : ℝ) * (Real.sqrt 2 - 1) + (g.2 : ℝ) - (stripIdx g : ℝ)

private noncomputable def phaseB (g : ℤ × ℤ) : ℝ :=
  (g.1 : ℝ) - (stripIdx g : ℝ) / Real.sqrt 2 - ((stripBijection g).1 : ℝ)

private noncomputable def phaseM0 (g : ℤ × ℤ) : ℤ :=
  nearInt (phaseA g - phaseB g * Real.sqrt 2)

private lemma phaseA_mem (g : ℤ × ℤ) : -1 / 2 < phaseA g ∧ phaseA g < 1 / 2 :=
  nearInt_strict_of_ne_half (ne_half_lin_t8 g.1 g.2)

private lemma phaseB_mem (g : ℤ × ℤ) : -1 / 2 < phaseB g ∧ phaseB g < 1 / 2 :=
  nearInt_strict_of_ne_half (ne_half_div_sqrt2 g.1 (stripIdx g))

private lemma stripBijection_snd_decomp (g : ℤ × ℤ) :
    (stripIdx g : ℝ) + ((stripBijection g).1 : ℝ) * (Real.sqrt 2 - 1) =
      ((stripIdx g + g.1 - g.2 - (stripBijection g).1 : ℤ) : ℝ) +
        (phaseA g - phaseB g * Real.sqrt 2) := by
  unfold phaseA phaseB
  have hdiv : (stripIdx g : ℝ) / Real.sqrt 2 * Real.sqrt 2 = (stripIdx g : ℝ) :=
    div_mul_cancel₀ _ sqrt_two_ne_zero
  push_cast
  linarith

private lemma stripBijection_snd_eq (g : ℤ × ℤ) :
    (stripBijection g).2 = stripIdx g + g.1 - g.2 - (stripBijection g).1 + phaseM0 g := by
  change nearInt ((stripIdx g : ℝ) + ((stripBijection g).1 : ℝ) * (Real.sqrt 2 - 1)) = _
  rw [nearInt_eq_iff, stripBijection_snd_decomp]
  unfold phaseM0
  push_cast
  exact ⟨by linarith [nearInt_le (phaseA g - phaseB g * Real.sqrt 2)],
    by linarith [nearInt_lt (phaseA g - phaseB g * Real.sqrt 2)]⟩

private lemma phaseGa_mem (g : ℤ × ℤ) :
    -1 / 2 < phaseB g * Real.sqrt 2 - phaseA g + (phaseM0 g : ℝ) ∧
    phaseB g * Real.sqrt 2 - phaseA g + (phaseM0 g : ℝ) < 1 / 2 := by
  have hm := stripBijection_snd_eq g
  have hd := stripBijection_snd_decomp g
  have hne : ∀ n : ℤ, (stripIdx g : ℝ) + ((stripBijection g).1 : ℝ) * (Real.sqrt 2 - 1) -
      (n : ℝ) ≠ -1 / 2 := fun n => by
    rw [add_comm (stripIdx g : ℝ)]
    exact ne_half_lin_t8 (stripBijection g).1 (stripIdx g) n
  have hstrict := nearInt_strict_of_ne_half hne
  have hm_def : nearInt ((stripIdx g : ℝ) + ((stripBijection g).1 : ℝ) * (Real.sqrt 2 - 1)) =
      (stripBijection g).2 := rfl
  rw [hm_def, hm, hd] at hstrict
  push_cast at hstrict
  exact ⟨by linarith [hstrict.2], by linarith [hstrict.1]⟩

private lemma phaseM0_cases (g : ℤ × ℤ) :
    phaseM0 g = -1 ∨ phaseM0 g = 0 ∨ phaseM0 g = 1 := by
  have ha := phaseA_mem g
  have hb := phaseB_mem g
  have hga := phaseGa_mem g
  have hb1 : -1 < phaseB g * Real.sqrt 2 := by
    have h0 : (-1 / 2 : ℝ) ≤ phaseB g := by linarith [hb.1]
    linarith [mul_le_mul_of_nonneg_right h0 (le_of_lt sqrt_two_pos), sqrt_two_bounds.2]
  have hb2 : phaseB g * Real.sqrt 2 < 1 := by
    have := mul_lt_mul_of_pos_right hb.2 sqrt_two_pos; linarith [sqrt_two_bounds.2]
  have hlo : (-2 : ℝ) < (phaseM0 g : ℝ) := by linarith [ha.1, hga.1]
  have hhi : (phaseM0 g : ℝ) < 2 := by linarith [ha.2, hga.2]
  have h1 : (-2 : ℤ) < phaseM0 g := by exact_mod_cast hlo
  have h2 : phaseM0 g < 2 := by exact_mod_cast hhi
  omega

/-- `stripBijection` and `stripInverse` are two-sided inverses on `Z^2`, and `stripBijection` is
an odd origin-fixing global bijection (OEIS A307110). -/
theorem stripBijection_leftInverse_and_bijective :
    Function.LeftInverse stripInverse stripBijection ∧
    Function.RightInverse stripInverse stripBijection ∧
    Function.Bijective stripBijection ∧
    stripBijection (0, 0) = (0, 0) ∧
    ∀ g : ℤ × ℤ, stripBijection (-g) = -stripBijection g := by
  have hL : Function.LeftInverse stripInverse stripBijection := by
    intro ⟨i, j⟩
    set r : ℤ := nearInt ((i : ℝ) * (Real.sqrt 2 - 1) + (j : ℝ))
    set k : ℤ := nearInt ((i : ℝ) - (r : ℝ) / Real.sqrt 2)
    set m : ℤ := nearInt ((r : ℝ) + (k : ℝ) * (Real.sqrt 2 - 1))
    have hr := nearInt_strict_of_ne_half (ne_half_lin_t8 i j)
    have hk := nearInt_strict_of_ne_half (ne_half_div_sqrt2 i r)
    have hm := nearInt_strict_of_ne_half (x := (r : ℝ) + (k : ℝ) * (Real.sqrt 2 - 1)) (fun n => by
      rw [add_comm (r : ℝ)]; exact ne_half_lin_t8 k r n)
    have hr' : nearInt (-(k : ℝ) * (Real.sqrt 2 - 1) + (m : ℝ)) = r := by
      rw [nearInt_eq_iff]
      exact ⟨by linarith [hm.2], by linarith [hm.1]⟩
    have hi' : nearInt ((k : ℝ) + (r : ℝ) / Real.sqrt 2) = i := by
      rw [nearInt_eq_iff]
      exact ⟨by linarith [hk.2], by linarith [hk.1]⟩
    have hj' : nearInt ((r : ℝ) - (i : ℝ) * (Real.sqrt 2 - 1)) = j := by
      rw [nearInt_eq_iff]
      exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hm_eq : stripBijection (i, j) = (k, m) := rfl
    rw [hm_eq]
    unfold stripInverse; dsimp only
    rw [hr', hi', hj']
  have hR : Function.RightInverse stripInverse stripBijection := by
    intro ⟨k, m⟩
    have hneg_ne : ∀ a b n : ℤ, -(a : ℝ) * (Real.sqrt 2 - 1) + (b : ℝ) - (n : ℝ) ≠ -1 / 2 :=
      fun a b n => by simpa only [Int.cast_neg, neg_mul] using ne_half_lin_t8 (-a) b n
    have hadd_ne : ∀ a b n : ℤ, (a : ℝ) + (b : ℝ) / Real.sqrt 2 - (n : ℝ) ≠ -1 / 2 :=
      fun a b n => by
        simpa only [Int.cast_neg, neg_div, sub_neg_eq_add] using ne_half_div_sqrt2 a (-b) n
    set r : ℤ := nearInt (-(k : ℝ) * (Real.sqrt 2 - 1) + (m : ℝ))
    set i : ℤ := nearInt ((k : ℝ) + (r : ℝ) / Real.sqrt 2)
    set j : ℤ := nearInt ((r : ℝ) - (i : ℝ) * (Real.sqrt 2 - 1))
    have hr := nearInt_strict_of_ne_half (hneg_ne k m)
    have hi := nearInt_strict_of_ne_half (hadd_ne k r)
    have hj := nearInt_strict_of_ne_half (x := (r : ℝ) - (i : ℝ) * (Real.sqrt 2 - 1)) (fun n => by
      rw [show (r : ℝ) - (i : ℝ) * (Real.sqrt 2 - 1) = -(i : ℝ) * (Real.sqrt 2 - 1) + (r : ℝ)
        by ring]
      exact hneg_ne i r n)
    have hr' : nearInt ((i : ℝ) * (Real.sqrt 2 - 1) + (j : ℝ)) = r := by
      rw [nearInt_eq_iff]
      exact ⟨by linarith [hj.2], by linarith [hj.1]⟩
    have hk' : nearInt ((i : ℝ) - (r : ℝ) / Real.sqrt 2) = k := by
      rw [nearInt_eq_iff]
      exact ⟨by linarith [hi.2], by linarith [hi.1]⟩
    have hm' : nearInt ((r : ℝ) + (k : ℝ) * (Real.sqrt 2 - 1)) = m := by
      rw [nearInt_eq_iff]
      exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hij_eq : stripInverse (k, m) = (i, j) := rfl
    rw [hij_eq]
    unfold stripBijection; dsimp only
    rw [hr', hk', hm']
  have h0 : stripBijection (0, 0) = (0, 0) := by
    have hz : nearInt 0 = 0 := nearInt_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    simp only [stripBijection, Int.cast_zero, zero_mul, add_zero, zero_div, sub_zero, hz]
  have hodd : ∀ g : ℤ × ℤ, stripBijection (-g) = -stripBijection g := by
    intro ⟨i, j⟩
    set r : ℤ := nearInt ((i : ℝ) * (Real.sqrt 2 - 1) + (j : ℝ))
    set k : ℤ := nearInt ((i : ℝ) - (r : ℝ) / Real.sqrt 2)
    have hr1 : nearInt ((-i : ℤ) * (Real.sqrt 2 - 1) + (-j : ℤ)) = -r := by
      rw [show ((-i : ℤ) : ℝ) * (Real.sqrt 2 - 1) + ((-j : ℤ) : ℝ) =
        -((i : ℝ) * (Real.sqrt 2 - 1) + (j : ℝ)) by push_cast; ring]
      exact nearInt_neg_of_strict (nearInt_strict_of_ne_half (ne_half_lin_t8 i j)).1
    have hk1 : nearInt ((-i : ℤ) - (-r : ℤ) / Real.sqrt 2) = -k := by
      rw [show ((-i : ℤ) : ℝ) - ((-r : ℤ) : ℝ) / Real.sqrt 2 =
        -((i : ℝ) - (r : ℝ) / Real.sqrt 2) by push_cast; ring]
      exact nearInt_neg_of_strict (nearInt_strict_of_ne_half (ne_half_div_sqrt2 i r)).1
    have hm1 : nearInt ((-r : ℤ) + (-k : ℤ) * (Real.sqrt 2 - 1)) =
        -nearInt ((r : ℝ) + (k : ℝ) * (Real.sqrt 2 - 1)) := by
      rw [show ((-r : ℤ) : ℝ) + ((-k : ℤ) : ℝ) * (Real.sqrt 2 - 1) =
        -((r : ℝ) + (k : ℝ) * (Real.sqrt 2 - 1)) by push_cast; ring]
      exact nearInt_neg_of_strict (nearInt_strict_of_ne_half (fun n => by
        rw [add_comm (r : ℝ)]; exact ne_half_lin_t8 k r n)).1
    have hneg_pair : (-(i, j) : ℤ × ℤ) = (-i, -j) := rfl
    rw [hneg_pair]
    dsimp only [stripBijection]
    rw [hr1, hk1, hm1]
    rfl
  exact ⟨hL, hR, ⟨hL.injective, hR.surjective⟩, h0, hodd⟩

private lemma local_disp_coords (g : ℤ × ℤ) (di dj kp mp : ℤ) :
    let hbase : ℤ := stripIdx g + g.1 - g.2 - (stripBijection g).1
    (symGridG (g.1 + di, g.2 + dj)).1 - (symGridH ((stripBijection g).1 + kp, hbase + mp)).1 =
      Real.sin (Real.pi / 8) *
        (phaseB g * Real.sqrt 2 + ((di - kp : ℤ) : ℝ) * (Real.sqrt 2 + 1) -
          ((dj + mp : ℤ) : ℝ)) ∧
    (symGridG (g.1 + di, g.2 + dj)).2 - (symGridH ((stripBijection g).1 + kp, hbase + mp)).2 =
      Real.cos (Real.pi / 8) *
        (2 * phaseA g - phaseB g * Real.sqrt 2 + ((di + kp : ℤ) : ℝ) * (Real.sqrt 2 - 1) +
          ((dj - mp : ℤ) : ℝ)) := by
  intro hbase
  have hdiv : (stripIdx g : ℝ) / Real.sqrt 2 = (stripIdx g : ℝ) * Real.sqrt 2 / 2 := by
    field_simp [sqrt_two_ne_zero]; rw [sq_sqrt_two]
  constructor
  · simp only [symGridG, symGridH, cos_eq_cot_mul_sin]
    unfold hbase phaseB
    rw [hdiv]; push_cast
    ring_nf; rw [sq_sqrt_two]; ring1
  · simp only [symGridG, symGridH, sin_eq_tan_mul_cos]
    unfold hbase phaseA phaseB
    rw [hdiv]; push_cast
    ring_nf; rw [sq_sqrt_two]; ring1

private lemma strip_disp_eq (g : ℤ × ℤ) :
    (symGridG g).1 - (symGridH (stripBijection g)).1 =
      Real.sin (Real.pi / 8) * (phaseB g * Real.sqrt 2 - (phaseM0 g : ℝ)) ∧
    (symGridG g).2 - (symGridH (stripBijection g)).2 =
      Real.cos (Real.pi / 8) *
        (2 * phaseA g - phaseB g * Real.sqrt 2 - (phaseM0 g : ℝ)) := by
  have h := local_disp_coords g 0 0 0 (phaseM0 g)
  dsimp only at h
  have hg : (g.1 + 0, g.2 + 0) = g := by ext <;> simp only [add_zero]
  have hh : ((stripBijection g).1 + 0,
      stripIdx g + g.1 - g.2 - (stripBijection g).1 + phaseM0 g) = stripBijection g := by
    ext
    · simp only [add_zero]
    · exact (stripBijection_snd_eq g).symm
  rw [hg, hh] at h
  exact ⟨by convert h.1 using 2; push_cast; ring, by convert h.2 using 2; push_cast; ring⟩

private lemma strip_dist_sq_eq_phaseDistSq (g : ℤ × ℤ) :
    planeDist (symGridG g) (symGridH (stripBijection g)) ^ 2 =
      phaseDistSq (phaseA g) (phaseB g) := by
  rw [planeDist_sq]
  obtain ⟨h1, h2⟩ := strip_disp_eq g
  rw [h1, h2]
  unfold phaseDistSq phaseM0
  set m0 : ℝ := (nearInt (phaseA g - phaseB g * Real.sqrt 2) : ℝ)
  have hmul : (phaseB g - m0 / Real.sqrt 2) * Real.sqrt 2 = phaseB g * Real.sqrt 2 - m0 := by
    rw [sub_mul, div_mul_cancel₀ _ sqrt_two_ne_zero]
  have hx : (phaseB g * Real.sqrt 2 - m0) ^ 2 = 2 * (phaseB g - m0 / Real.sqrt 2) ^ 2 := by
    rw [← hmul, mul_pow, sq_sqrt_two]; ring1
  rw [mul_pow, mul_pow, sin_pi_div_eight_sq, cos_pi_div_eight_sq, hx]
  ring1

private lemma phaseDistSq_lt_stripBound_sq {a b : ℝ}
    (ha : -1 / 2 < a ∧ a < 1 / 2) (hb : -1 / 2 < b ∧ b < 1 / 2) :
    phaseDistSq a b < stripBound ^ 2 := by
  unfold phaseDistSq
  rw [stripBound_sq]
  set m0z : ℤ := nearInt (a - b * Real.sqrt 2)
  set m0 : ℝ := (m0z : ℝ)
  have hgle : -1 / 2 ≤ a - b * Real.sqrt 2 - m0 := nearInt_le _
  have hglt : a - b * Real.sqrt 2 - m0 < 1 / 2 := nearInt_lt _
  set ga : ℝ := b * Real.sqrt 2 - a + m0
  have hga1 : -1 / 2 < ga := lin_lt1 hglt 1 one_pos (le_of_eq (by unfold ga; ring1))
  have hga2 : ga ≤ 1 / 2 := lin_le1 hgle 1 zero_le_one (le_of_eq (by unfold ga; ring1))
  have hsq2 := sq_sqrt_two
  have hbs_l : -(Real.sqrt 2 / 2) < b * Real.sqrt 2 :=
    lin_lt1 (mul_lt_mul_of_pos_right hb.1 sqrt_two_pos) 1 one_pos (le_of_eq (by ring1))
  have hbs_u : b * Real.sqrt 2 < Real.sqrt 2 / 2 :=
    lin_lt1 (mul_lt_mul_of_pos_right hb.2 sqrt_two_pos) 1 one_pos (le_of_eq (by ring1))
  have hmcases : m0z = -1 ∨ m0z = 0 ∨ m0z = 1 := by
    have hb1 : -1 < b * Real.sqrt 2 :=
      lin_lt2 hbs_l sqrt_two_bounds.2.le 1 (1 / 2) one_pos (by norm_num1)
          (eq_nn (732233 / 2500000) (by norm_num1) (by ring1))
    have hb2 : b * Real.sqrt 2 < 1 :=
      lin_lt2 hbs_u sqrt_two_bounds.2.le 1 (1 / 2) one_pos (by norm_num1)
          (eq_nn (732233 / 2500000) (by norm_num1) (by ring1))
    have hlo : ((-2 : ℤ) : ℝ) < (m0z : ℝ) := by
      push_cast; change -2 < m0
      exact lin_lt3 hga1 ha.1.le hb2.le 1 1 1 one_pos zero_le_one zero_le_one
        (le_of_eq (by unfold ga; ring1))
    have hhi : (m0z : ℝ) < ((2 : ℤ) : ℝ) := by
      push_cast; change m0 < 2
      exact lin_lt3 ha.2 hb1.le hga2 1 1 1 one_pos zero_le_one zero_le_one
        (le_of_eq (by unfold ga; ring1))
    have h1 : (-2 : ℤ) < m0z := (Int.cast_lt (R := ℝ)).mp hlo
    have h2 : m0z < 2 := (Int.cast_lt (R := ℝ)).mp hhi
    omega
  have hrew : (1 - Real.sqrt 2 / 2) * (b - m0 / Real.sqrt 2) ^ 2 +
      (2 + Real.sqrt 2) / 4 * (2 * a - b * Real.sqrt 2 - m0) ^ 2 =
      (2 - Real.sqrt 2) / 4 * (b * Real.sqrt 2 - m0) ^ 2 +
        (2 + Real.sqrt 2) / 4 * (a - ga) ^ 2 := by
    have hmul : (b - m0 / Real.sqrt 2) * Real.sqrt 2 = b * Real.sqrt 2 - m0 := by
      rw [sub_mul, div_mul_cancel₀ _ sqrt_two_ne_zero]
    have hx : (b * Real.sqrt 2 - m0) ^ 2 = 2 * (b - m0 / Real.sqrt 2) ^ 2 := by
      rw [← hmul, mul_pow, hsq2]; ring1
    have hy : 2 * a - b * Real.sqrt 2 - m0 = a - ga := by unfold ga; ring1
    rw [hy, hx]; ring1
  rw [hrew]
  have hmul_pos : 0 < 2 - Real.sqrt 2 := s2u_lt 1 one_pos
      (eq_nn (732233 / 1250000) (by norm_num1) (by ring1))
  suffices hsuff : (3 - 2 * Real.sqrt 2) * (b * Real.sqrt 2 - m0) ^ 2 + (a - ga) ^ 2 < 1 by
    have h1 : (2 - Real.sqrt 2) * ((2 - Real.sqrt 2) / 4 * (b * Real.sqrt 2 - m0) ^ 2 +
        (2 + Real.sqrt 2) / 4 * (a - ga) ^ 2) =
        ((3 - 2 * Real.sqrt 2) * (b * Real.sqrt 2 - m0) ^ 2 + (a - ga) ^ 2) / 2 := by
      set U := (b * Real.sqrt 2 - m0) ^ 2; set V := (a - ga) ^ 2
      ring_nf; rw [hsq2]; ring1
    have h2 : (2 - Real.sqrt 2) * ((2 + Real.sqrt 2) / 4) = 1 / 2 := by
      ring_nf; rw [hsq2]; ring1
    have hlt_m : (2 - Real.sqrt 2) * ((2 - Real.sqrt 2) / 4 * (b * Real.sqrt 2 - m0) ^ 2 +
        (2 + Real.sqrt 2) / 4 * (a - ga) ^ 2) <
        (2 - Real.sqrt 2) * ((2 + Real.sqrt 2) / 4) := by
      rw [h1, h2]; exact lin_lt1 hsuff (1 / 2) (by norm_num1) (le_of_eq (by ring1))
    exact lt_of_mul_lt_mul_left hlt_m (le_of_lt hmul_pos)
  have hc : 0 < 3 - 2 * Real.sqrt 2 := s2u_lt 2 two_pos
      (eq_nn (107233 / 625000) (by norm_num1) (by ring1))
  have h48 : 0 < 8 - 4 * Real.sqrt 2 := s2u_lt 4 (by norm_num1)
      (eq_nn (732233 / 312500) (by norm_num1) (by ring1))
  have hx_half : (3 - 2 * Real.sqrt 2) * (Real.sqrt 2 / 2 + 1) ^ 2 = 1 / 2 := by
    ring_nf; simp only [hsq2, show Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 by rw [pow_succ, hsq2]]; ring1
  have hga_eq : a - ga = 2 * a - b * Real.sqrt 2 - m0 := by unfold ga; ring1
  rcases hmcases with hm | hm | hm
  · have hm0 : m0 = -1 := by simp only [m0, hm, Int.cast_neg, Int.cast_one]
    rw [hm0] at hga_eq hglt ⊢
    have hxb : (b * Real.sqrt 2 - (-1)) ^ 2 < (Real.sqrt 2 / 2 + 1) ^ 2 :=
      sq_lt_of_bounds (lin_lt2 hbs_l sqrt_two_bounds.1.le 1 0 one_pos le_rfl
          (eq_nn 2 (by norm_num1) (by ring1)))
        (lin_lt1 hbs_u 1 one_pos (le_of_eq (by ring1)))
    have hya : (a - ga) ^ 2 < 1 / 2 := by
      have h2 : (a - ga) ^ 2 < (Real.sqrt 2 / 2) ^ 2 := by
        rw [hga_eq]
        exact sq_lt_of_bounds (lin_lt2 ha.1 hbs_u.le 2 1 two_pos zero_le_one (le_of_eq (by ring1)))
          (lin_lt2 hglt hbs_u.le 2 1 two_pos zero_le_one (le_of_eq (by ring1)))
      rwa [div_pow, hsq2, show (2 : ℝ) / 2 ^ 2 = 1 / 2 by norm_num] at h2
    exact lin_lt2 (lt_of_lt_of_eq (mul_lt_mul_of_pos_left hxb hc) hx_half) hya.le
      1 1 one_pos zero_le_one (le_of_eq (by ring1))
  · have hm0 : m0 = 0 := by simp only [m0, hm, Int.cast_zero]
    rw [hm0, sub_zero] at hga_eq hgle hglt ⊢
    have hcoef : (3 - 2 * Real.sqrt 2) * (b * Real.sqrt 2) ^ 2 =
        (6 - 4 * Real.sqrt 2) * b ^ 2 := by rw [mul_pow, hsq2]; ring1
    rw [hcoef]
    by_cases hbp : 0 ≤ b
    · have hsq1 : (a - ga) ^ 2 ≤ (1 - b * Real.sqrt 2) ^ 2 := by
        rw [hga_eq]
        exact sq_le_of_bounds (lin_le1 hgle 2 zero_le_two (le_of_eq (by ring1)))
          (lin_le1 ha.2.le 2 zero_le_two (le_of_eq (by ring1)))
      rcases eq_or_lt_of_le hbp with hb0 | hbp'
      · rw [hga_eq, ← hb0, zero_mul, sub_zero]
        have hlt : (2 * a) ^ 2 < (1 : ℝ) ^ 2 :=
          sq_lt_of_bounds (lin_lt1 ha.1 2 two_pos (le_of_eq (by ring1)))
            (lin_lt1 ha.2 2 two_pos (le_of_eq (by ring1)))
        simpa only [mul_zero, zero_pow two_ne_zero, zero_add, one_pow] using hlt
      · have hpoly : (6 - 4 * Real.sqrt 2) * b ^ 2 + (1 - b * Real.sqrt 2) ^ 2 - 1 =
            b * ((8 - 4 * Real.sqrt 2) * b - 2 * Real.sqrt 2) := by
          ring_nf; rw [hsq2]; ring1
        have hneg : (8 - 4 * Real.sqrt 2) * b - 2 * Real.sqrt 2 < 0 :=
          lin_lt2 (mul_lt_mul_of_pos_left hb.2 h48) sqrt_two_bounds.1.le
            1 4 one_pos (by norm_num1) (eq_nn (828427 / 500000) (by norm_num1) (by ring1))
        exact lt_of_le_of_lt (add_le_add le_rfl hsq1)
          (sub_neg.mp (by rw [hpoly]; exact mul_neg_of_pos_of_neg hbp' hneg))
    · have hbn : b < 0 := not_le.mp hbp
      have hsq1 : (a - ga) ^ 2 < (1 + b * Real.sqrt 2) ^ 2 := by
        rw [hga_eq]
        exact sq_lt_of_bounds (lin_lt1 ha.1 2 two_pos (le_of_eq (by ring1)))
          (lin_lt1 hglt 2 two_pos (le_of_eq (by ring1)))
      have hpoly : (6 - 4 * Real.sqrt 2) * b ^ 2 + (1 + b * Real.sqrt 2) ^ 2 - 1 =
          (-b) * ((8 - 4 * Real.sqrt 2) * (-b) - 2 * Real.sqrt 2) := by
        ring_nf; rw [hsq2]; ring1
      have hnb : -b < 1 / 2 := lin_lt1 hb.1 1 one_pos (le_of_eq (by ring1))
      have hneg : (8 - 4 * Real.sqrt 2) * (-b) - 2 * Real.sqrt 2 < 0 :=
        lin_lt2 (mul_lt_mul_of_pos_left hnb h48)
          sqrt_two_bounds.1.le 1 4 one_pos (by norm_num1)
              (eq_nn (828427 / 500000) (by norm_num1) (by ring1))
      exact lt_trans (add_lt_add_of_le_of_lt le_rfl hsq1)
        (sub_neg.mp (by rw [hpoly]; exact mul_neg_of_pos_of_neg (neg_pos.mpr hbn) hneg))
  · have hm0 : m0 = 1 := by simp only [m0, hm, Int.cast_one]
    rw [hm0] at hga_eq hgle ⊢
    have hxb : (b * Real.sqrt 2 - 1) ^ 2 < (Real.sqrt 2 / 2 + 1) ^ 2 :=
      sq_lt_of_bounds (lin_lt1 hbs_l 1 one_pos (le_of_eq (by ring1)))
        (lin_lt1 hbs_u 1 one_pos (eq_nn 2 (by norm_num1) (by ring1)))
    have hya : (a - ga) ^ 2 < 1 / 2 := by
      have h2 : (a - ga) ^ 2 < (Real.sqrt 2 / 2) ^ 2 := by
        rw [hga_eq]
        exact sq_lt_of_bounds (lin_lt2 hbs_l hgle 1 2 one_pos zero_le_two (le_of_eq (by ring1)))
          (lin_lt2 ha.2 hbs_l.le 2 1 two_pos zero_le_one (le_of_eq (by ring1)))
      rwa [div_pow, hsq2, show (2 : ℝ) / 2 ^ 2 = 1 / 2 by norm_num] at h2
    exact lin_lt2 (lt_of_lt_of_eq (mul_lt_mul_of_pos_left hxb hc) hx_half) hya.le
      1 1 one_pos zero_le_one (le_of_eq (by ring1))

/-! ### Section 4. One-Dimensional and Two-Dimensional Kronecker Density for `sqrt 2` -/

private lemma exists_nat_pos_frac_sqrt_two_lt (M : ℕ) (hM : 0 < M) :
    ∃ n : ℕ, 0 < n ∧
      |(n : ℝ) * Real.sqrt 2 - (⌊(n : ℝ) * Real.sqrt 2⌋ : ℝ)| < 1 / (M : ℝ) ∨
      0 < n ∧
      |((⌊(n : ℝ) * Real.sqrt 2⌋ : ℝ) + 1) - (n : ℝ) * Real.sqrt 2| < 1 / (M : ℝ) := by
  let bucket : Fin (M + 1) → Fin M := fun i =>
    let f : ℝ := (i.1 : ℝ) * Real.sqrt 2 - (⌊(i.1 : ℝ) * Real.sqrt 2⌋ : ℝ)
    ⟨(⌊(M : ℝ) * f⌋).toNat % M, Nat.mod_lt _ hM⟩
  have hnotinj : ¬Function.Injective bucket := fun hinj =>
    Nat.not_lt.mpr (Fintype.card_le_of_injective bucket hinj)
      (by simp only [Fintype.card_fin]; omega)
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨i, j, hij, hne⟩
  wlog hlt : i.1 < j.1 generalizing i j
  · exact this j i hij.symm hne.symm (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hne.symm))
  have hbucket_val : ∀ t : Fin (M + 1),
      let f : ℝ := (t.1 : ℝ) * Real.sqrt 2 - (⌊(t.1 : ℝ) * Real.sqrt 2⌋ : ℝ)
      ((bucket t).1 : ℝ) ≤ (M : ℝ) * f ∧ (M : ℝ) * f < ((bucket t).1 : ℝ) + 1 := by
    intro t
    set f : ℝ := (t.1 : ℝ) * Real.sqrt 2 - (⌊(t.1 : ℝ) * Real.sqrt 2⌋ : ℝ)
    have hf0 : 0 ≤ f := sub_nonneg.mpr (Int.floor_le _)
    have hf1 : f < 1 := by linarith [Int.lt_floor_add_one ((t.1 : ℝ) * Real.sqrt 2)]
    have hMf0 : 0 ≤ (M : ℝ) * f := mul_nonneg (Nat.cast_nonneg M) hf0
    have hMfM : (M : ℝ) * f < (M : ℝ) := mul_lt_of_lt_one_right (by exact_mod_cast hM) hf1
    have hfl0 : 0 ≤ ⌊(M : ℝ) * f⌋ := Int.floor_nonneg.mpr hMf0
    have hflM : ⌊(M : ℝ) * f⌋ < (M : ℤ) := Int.floor_lt.mpr hMfM
    have htn : (⌊(M : ℝ) * f⌋).toNat < M := by omega
    have hmod : (bucket t).1 = (⌊(M : ℝ) * f⌋).toNat := Nat.mod_eq_of_lt htn
    have hcast : ((bucket t).1 : ℝ) = (⌊(M : ℝ) * f⌋ : ℝ) := by
      rw [hmod]
      exact_mod_cast Int.toNat_of_nonneg hfl0
    rw [hcast]
    exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have hbi := hbucket_val i
  have hbj := hbucket_val j
  rw [hij] at hbi
  set fi : ℝ := (i.1 : ℝ) * Real.sqrt 2 - (⌊(i.1 : ℝ) * Real.sqrt 2⌋ : ℝ)
  set fj : ℝ := (j.1 : ℝ) * Real.sqrt 2 - (⌊(j.1 : ℝ) * Real.sqrt 2⌋ : ℝ)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hdiff : |fj - fi| < 1 / (M : ℝ) := by
    dsimp only at hbi hbj
    rw [lt_div_iff₀ hMpos, ← abs_of_pos hMpos, ← abs_mul, abs_lt]
    exact ⟨by linarith, by linarith⟩
  set n : ℕ := j.1 - i.1
  have hnpos : 0 < n := by omega
  have hnsub : (n : ℝ) * Real.sqrt 2 =
      ((⌊(j.1 : ℝ) * Real.sqrt 2⌋ - ⌊(i.1 : ℝ) * Real.sqrt 2⌋ : ℤ) : ℝ) + (fj - fi) := by
    have hcast : (n : ℝ) = (j.1 : ℝ) - (i.1 : ℝ) := Nat.cast_sub (le_of_lt hlt)
    rw [hcast]; unfold fi fj; push_cast; ring1
  refine ⟨n, ?_⟩
  set K : ℤ := ⌊(j.1 : ℝ) * Real.sqrt 2⌋ - ⌊(i.1 : ℝ) * Real.sqrt 2⌋
  have h1M : 1 / (M : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hM) (le_of_lt hMpos)
  by_cases hge : 0 ≤ fj - fi
  · left
    refine ⟨hnpos, ?_⟩
    have hfl : ⌊(n : ℝ) * Real.sqrt 2⌋ = K := by
      rw [Int.floor_eq_iff, hnsub]
      exact ⟨by linarith, by linarith [(abs_lt.mp hdiff).2]⟩
    rw [hfl, hnsub, add_sub_cancel_left]
    exact hdiff
  · right
    refine ⟨hnpos, ?_⟩
    have hfl : ⌊(n : ℝ) * Real.sqrt 2⌋ = K - 1 := by
      rw [Int.floor_eq_iff, hnsub]; push_cast
      exact ⟨by linarith [(abs_lt.mp hdiff).1], by linarith⟩
    rw [hfl, hnsub]; push_cast
    rw [show (K : ℝ) - 1 + 1 - ((K : ℝ) + (fj - fi)) = -(fj - fi) by ring, abs_neg]
    exact hdiff

private lemma dense_int_mul_sqrt_two_mod_one (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m k : ℤ, |(m : ℝ) * Real.sqrt 2 + (k : ℝ) - x| < ε := by
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  have hMpos : 0 < M := by
    have : (0 : ℝ) < (M : ℝ) := lt_trans (by positivity) hM
    exact_mod_cast this
  have h1M : 1 / (M : ℝ) < ε := by
    rw [div_lt_iff₀ (by exact_mod_cast hMpos)]
    have := (div_lt_iff₀ hε).mp hM
    linarith
  obtain ⟨n, ⟨hn, hsmall⟩ | ⟨hn, hsmall⟩⟩ := exists_nat_pos_frac_sqrt_two_lt M hMpos
  · set p : ℤ := ⌊(n : ℝ) * Real.sqrt 2⌋
    set δ : ℝ := (n : ℝ) * Real.sqrt 2 - (p : ℝ)
    have hδpos : 0 < δ := by
      have hge : 0 ≤ δ := sub_nonneg.mpr (Int.floor_le _)
      rcases eq_or_lt_of_le hge with heq | hgt
      · exfalso
        have h1 : (p : ℝ) = (n : ℝ) * Real.sqrt 2 := by linarith
        have hc : ((p ^ 2 : ℤ) : ℝ) = ((2 * (n : ℤ) ^ 2 : ℤ) : ℝ) := by
          push_cast; rw [h1, mul_pow, sq_sqrt_two]; ring1
        exact int_sq_ne_two_mul_sq (by exact_mod_cast ne_of_gt hn) (Int.cast_injective hc)
      · exact hgt
    have hδlt : δ < ε := lt_trans (by rwa [abs_of_pos hδpos] at hsmall) h1M
    set q : ℤ := ⌊x / δ⌋
    refine ⟨q * (n : ℤ), -(q * p), ?_⟩
    have hrew : ((q * (n : ℤ) : ℤ) : ℝ) * Real.sqrt 2 + ((-(q * p) : ℤ) : ℝ) - x =
        (q : ℝ) * δ - x := by unfold δ; push_cast; ring1
    rw [hrew, abs_lt]
    have h1 := (le_div_iff₀ hδpos).mp (Int.floor_le (x / δ))
    have h2 := (div_lt_iff₀ hδpos).mp (Int.lt_floor_add_one (x / δ))
    exact ⟨by linarith, by linarith⟩
  · set p : ℤ := ⌊(n : ℝ) * Real.sqrt 2⌋ + 1
    set δ : ℝ := (p : ℝ) - (n : ℝ) * Real.sqrt 2
    have hδpos : 0 < δ := by
      unfold δ p; push_cast; linarith [Int.lt_floor_add_one ((n : ℝ) * Real.sqrt 2)]
    have hδlt : δ < ε := by
      have hd1 : δ < 1 / (M : ℝ) := by
        have hpos' : 0 < (⌊(n : ℝ) * Real.sqrt 2⌋ : ℝ) + 1 - (n : ℝ) * Real.sqrt 2 := by
          linarith [Int.lt_floor_add_one ((n : ℝ) * Real.sqrt 2)]
        rw [abs_of_pos hpos'] at hsmall
        unfold δ p; push_cast; exact hsmall
      exact lt_trans hd1 h1M
    set q : ℤ := ⌊x / δ⌋
    refine ⟨-(q * (n : ℤ)), q * p, ?_⟩
    have hrew : ((-(q * (n : ℤ)) : ℤ) : ℝ) * Real.sqrt 2 + ((q * p : ℤ) : ℝ) - x =
        (q : ℝ) * δ - x := by unfold δ; push_cast; ring1
    rw [hrew, abs_lt]
    have h1 := (le_div_iff₀ hδpos).mp (Int.floor_le (x / δ))
    have h2 := (div_lt_iff₀ hδpos).mp (Int.lt_floor_add_one (x / δ))
    exact ⟨by linarith, by linarith⟩

private lemma exists_grid_phase_near_neg_half_zero {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 4) :
    ∃ g : ℤ × ℤ, phaseA g < -1 / 2 + δ ∧ |phaseB g| < δ ∧ phaseM0 g = 0 := by
  obtain ⟨m, k, hmk⟩ := dense_int_mul_sqrt_two_mod_one (-1 / 2 + δ / 2) (half_pos hδ)
  set g : ℤ × ℤ := (m, m + k)
  have harg : (g.1 : ℝ) * (Real.sqrt 2 - 1) + (g.2 : ℝ) = (m : ℝ) * Real.sqrt 2 + (k : ℝ) := by
    simp only [g]; push_cast; ring1
  have hlo : -1 / 2 < (m : ℝ) * Real.sqrt 2 + (k : ℝ) := by linarith [(abs_lt.mp hmk).1]
  have hhi : (m : ℝ) * Real.sqrt 2 + (k : ℝ) < -1 / 2 + δ := by linarith [(abs_lt.mp hmk).2]
  have hr0 : stripIdx g = 0 := by
    unfold stripIdx
    rw [harg, nearInt_eq_iff]; push_cast
    exact ⟨by linarith, by linarith⟩
  have ha : phaseA g = (m : ℝ) * Real.sqrt 2 + (k : ℝ) := by
    unfold phaseA; rw [harg, hr0]; simp only [Int.cast_zero, sub_zero]
  have hk : (stripBijection g).1 = m := by
    change nearInt ((g.1 : ℝ) - (stripIdx g : ℝ) / Real.sqrt 2) = m
    rw [hr0]; simp only [g, Int.cast_zero, zero_div, sub_zero]
    exact nearInt_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hb : phaseB g = 0 := by
    unfold phaseB; rw [hr0, hk]; simp only [g, Int.cast_zero, zero_div, sub_zero, sub_self]
  have hm0 : phaseM0 g = 0 := by
    unfold phaseM0; rw [ha, hb, zero_mul, sub_zero, nearInt_eq_iff]; push_cast
    exact ⟨by linarith, by linarith⟩
  refine ⟨g, by linarith, ?_, hm0⟩
  rw [hb, abs_zero]; exact hδ

/-- `stripBijection` keeps every pair strictly closer than `stripBound = cos (pi / 8)`, and
`cos (pi / 8)` is the sharp supremum displacement over `Z^2` (OEIS A307110, A144981). -/
theorem stripBijection_strict_upper_and_sharp :
    (∀ g : ℤ × ℤ, planeDist (symGridG g) (symGridH (stripBijection g)) < stripBound) ∧
    ∀ ε : ℝ, 0 < ε →
      ∃ g : ℤ × ℤ, stripBound - ε < planeDist (symGridG g) (symGridH (stripBijection g)) := by
  refine ⟨fun g => ?_, fun ε hε => ?_⟩
  · rw [planeDist_lt_iff (le_of_lt stripBound_pos), ← planeDist_sq, strip_dist_sq_eq_phaseDistSq]
    exact phaseDistSq_lt_stripBound_sq (phaseA_mem g) (phaseB_mem g)
  · set δ : ℝ := min (1 / 8) (ε / 4)
    have hδ : 0 < δ := lt_min (by norm_num1) (by positivity)
    have hδ8 : δ ≤ 1 / 8 := min_le_left _ _
    obtain ⟨g, ha, hb, hm0⟩ := exists_grid_phase_near_neg_half_zero hδ (by linarith)
    refine ⟨g, ?_⟩
    have h2 : (symGridG g).2 - (symGridH (stripBijection g)).2 =
        Real.cos (Real.pi / 8) * (2 * phaseA g - phaseB g * Real.sqrt 2) := by
      rw [(strip_disp_eq g).2, hm0]; simp only [Int.cast_zero, sub_zero]
    have hneg : 2 * phaseA g - phaseB g * Real.sqrt 2 < -1 + 4 * δ := by
      have h1 : -(δ * Real.sqrt 2) < phaseB g * Real.sqrt 2 := by
        simpa only [neg_mul] using mul_lt_mul_of_pos_right (abs_lt.mp hb).1 sqrt_two_pos
      have h2 : δ * Real.sqrt 2 < 2 * δ := by
        have hs : Real.sqrt 2 < 2 := by linarith only [sqrt_two_bounds.2]
        linarith [mul_lt_mul_of_pos_left hs hδ]
      linarith
    have hc1 : Real.cos (Real.pi / 8) ≤ 1 := Real.cos_le_one _
    have hydist : stripBound - ε < -((symGridG g).2 - (symGridH (stripBijection g)).2) := by
      rw [h2]; unfold stripBound
      have h4δ : 4 * δ ≤ ε := by linarith [min_le_right (1 / 8 : ℝ) (ε / 4)]
      have h1 := mul_lt_mul_of_pos_left hneg cos_pi_div_eight_pos
      have h2 : 4 * δ * Real.cos (Real.pi / 8) ≤ 4 * δ :=
        mul_le_of_le_one_right (by positivity) hc1
      linarith
    have hle : -((symGridG g).2 - (symGridH (stripBijection g)).2) ≤
        planeDist (symGridG g) (symGridH (stripBijection g)) := by
      unfold planeDist
      calc -((symGridG g).2 - (symGridH (stripBijection g)).2)
          ≤ Real.sqrt (((symGridG g).2 - (symGridH (stripBijection g)).2) ^ 2) := by
            rw [Real.sqrt_sq_eq_abs]; exact neg_le_abs _
        _ ≤ Real.sqrt (((symGridG g).1 - (symGridH (stripBijection g)).1) ^ 2 +
              ((symGridG g).2 - (symGridH (stripBijection g)).2) ^ 2) := by
            have hnn := sq_nonneg ((symGridG g).1 - (symGridH (stripBijection g)).1)
            exact Real.sqrt_le_sqrt (by linarith)
    exact lt_of_lt_of_le hydist hle

/-! ### Section 5. Six-Cap Classification and Sharp `L_infty >= 4` Separation -/

private def IsBad (g : ℤ × ℤ) : Prop :=
  minimaxBound ≤ planeDist (symGridG g) (symGridH (stripBijection g))

private lemma isBad_iff_phaseDistSq (g : ℤ × ℤ) :
    IsBad g ↔ minimaxBound ^ 2 ≤ phaseDistSq (phaseA g) (phaseB g) := by
  unfold IsBad
  rw [le_planeDist_iff (le_of_lt minimaxBound_pos), ← planeDist_sq, strip_dist_sq_eq_phaseDistSq]

private lemma isBad_neg_iff (g : ℤ × ℤ) : IsBad (-g) ↔ IsBad g := by
  unfold IsBad
  have hodd := stripBijection_leftInverse_and_bijective.2.2.2.2 g
  have heq : planeDist (symGridG (-g)) (symGridH (stripBijection (-g))) =
      planeDist (symGridG g) (symGridH (stripBijection g)) := by
    rw [hodd]
    unfold planeDist symGridG symGridH
    congr 1
    simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
    ring1
  rw [heq]

private lemma phase_neg (g : ℤ × ℤ) :
    phaseA (-g) = -phaseA g ∧ phaseB (-g) = -phaseB g ∧ phaseM0 (-g) = -phaseM0 g := by
  have hr : stripIdx (-g) = -stripIdx g := by
    unfold stripIdx
    rw [show ((-g).1 : ℝ) * (Real.sqrt 2 - 1) + ((-g).2 : ℝ) =
      -((g.1 : ℝ) * (Real.sqrt 2 - 1) + (g.2 : ℝ)) by
      simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]; ring]
    exact nearInt_neg_of_strict (phaseA_mem g).1
  have hodd := stripBijection_leftInverse_and_bijective.2.2.2.2 g
  have ha : phaseA (-g) = -phaseA g := by
    unfold phaseA; rw [hr]
    simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]; ring1
  have hb : phaseB (-g) = -phaseB g := by
    unfold phaseB; rw [hr, hodd]
    simp only [Prod.fst_neg, Int.cast_neg]; ring1
  have hm : phaseM0 (-g) = -phaseM0 g := by
    unfold phaseM0; rw [ha, hb]
    rw [show -phaseA g - -phaseB g * Real.sqrt 2 = -(phaseA g - phaseB g * Real.sqrt 2) by ring]
    have hga := phaseGa_mem g
    exact nearInt_neg_of_strict (by unfold phaseM0 at hga; linarith [hga.2])
  exact ⟨ha, hb, hm⟩

private lemma bad_phase_box_neg1 {a b : ℝ} (ha : -1 / 2 < a ∧ a < 1 / 2)
    (hb : -1 / 2 < b ∧ b < 1 / 2) (hm : nearInt (a - b * Real.sqrt 2) = -1)
    (hscaled : 15 - 10 * Real.sqrt 2 ≤
      (3 - 2 * Real.sqrt 2) * (b * Real.sqrt 2 - (-1)) ^ 2 +
        (2 * a - b * Real.sqrt 2 + 1) ^ 2) :
    (a < -11 / 25 ∧ 11 / 25 < b) ∨ (13 / 100 < a ∧ a < 21 / 100 ∧ 11 / 25 < b) := by
  have hsq2 := sq_sqrt_two
  have hc : 0 < 3 - 2 * Real.sqrt 2 := s2u_lt 2 two_pos
      (eq_nn (107233 / 625000) (by norm_num1) (by ring1))
  have hnr1 := nearInt_le (a - b * Real.sqrt 2)
  have hnr2 := nearInt_lt (a - b * Real.sqrt 2)
  rw [hm, Int.cast_neg, Int.cast_one] at hnr1 hnr2
  set y : ℝ := 2 * a - b * Real.sqrt 2 + 1
  have c_ub : ∀ {q v : ℝ}, b < q →
      (3 - 2 * Real.sqrt 2) * (q * Real.sqrt 2 + 1) ^ 2 = v →
      (3 - 2 * Real.sqrt 2) * (b * Real.sqrt 2 - (-1)) ^ 2 < v := by
    intro q v hbq hid
    rw [← hid]; refine mul_lt_mul_of_pos_left (sq_lt_sq.mpr ?_) hc
    have h1 := mul_lt_mul_of_pos_right hbq sqrt_two_pos
    have h2 := mul_lt_mul_of_pos_right hb.1 sqrt_two_pos
    have hp0 : 0 < b * Real.sqrt 2 - -1 :=
      lin_lt2 h2 sqrt_two_bounds.2.le 1 (1 / 2) one_pos (by norm_num1)
          (eq_nn (732233 / 2500000) (by norm_num1) (by ring1))
    have hq0 : 0 < q * Real.sqrt 2 + 1 :=
      lin_lt2 hp0 h1.le 1 1 one_pos zero_le_one (le_of_eq (by ring1))
    rw [abs_of_pos hp0, abs_of_pos hq0]
    exact lin_lt1 h1 1 one_pos (le_of_eq (by ring1))
  have hb_hi0 : 447 / 1000 < b := by
    by_contra hle; push Not at hle
    have hbs := mul_le_mul_of_nonneg_right hle sqrt_two_pos.le
    have hx1 : b * Real.sqrt 2 - (-1) ≤ 447 / 1000 * Real.sqrt 2 + 1 :=
      lin_le1 hbs 1 zero_le_one (le_of_eq (by ring1))
    have hx0 : 0 < b * Real.sqrt 2 - (-1) :=
      lin_lt2 (mul_lt_mul_of_pos_right hb.1 sqrt_two_pos) sqrt_two_bounds.2.le
        1 (1 / 2) one_pos (by norm_num1) (eq_nn (732233 / 2500000) (by norm_num1) (by ring1))
    have hx2 := pow_le_pow_left₀ hx0.le hx1 2
    have hy2 : y ^ 2 ≤ 2 * (447 / 1000) ^ 2 := by
      have habs : |y| ≤ 447 / 1000 * Real.sqrt 2 := abs_le.mpr
        ⟨lin_le2 ha.1.le hbs 2 1 zero_le_two zero_le_one (le_of_eq (by unfold y; ring1)),
         lin_le2 hnr2.le hbs 2 1 zero_le_two zero_le_one (le_of_eq (by unfold y; ring1))⟩
      have h1 : y ^ 2 ≤ (447 / 1000 * Real.sqrt 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      rwa [mul_pow, hsq2, mul_comm] at h1
    have hmul := mul_le_mul_of_nonneg_left hx2 hc.le
    have hexp : (3 - 2 * Real.sqrt 2) * (447 / 1000 * Real.sqrt 2 + 1) ^ 2 =
        311427 / 500000 - 29309 / 250000 * Real.sqrt 2 := by
      linear_combination ((3 - 2 * Real.sqrt 2) * (199809 / 1000000) - 447 / 250) * hsq2
    rw [hexp] at hmul
    exact not_lt_of_ge (le_trans hscaled (add_le_add hmul hy2))
      (s2u_lt (2470691 / 250000) (by norm_num1)
          (eq_nn (371483003 / 312500000000) (by norm_num1) (by ring1)))
  have hb_hi : 11 / 25 < b := lt_trans (by norm_num1) hb_hi0
  have hx_half := c_ub hb.2 (show (3 - 2 * Real.sqrt 2) * (1 / 2 * Real.sqrt 2 + 1) ^ 2 =
    1 / 2 by linear_combination ((3 - 2 * Real.sqrt 2) * (1 / 4) - 2) * hsq2)
  have habs_y : 598 / 1000 < |y| := by
    have h1 := sq_lt_sq.mp (show (598 / 1000 : ℝ) ^ 2 < y ^ 2 from
      lin_lt3 hx_half hscaled sqrt_two_bounds.2.le 1 1 10 one_pos zero_le_one (by norm_num1)
        (eq_nn (13 / 50000) (by norm_num1) (by ring1)))
    rwa [abs_of_pos (by norm_num1)] at h1
  have hbs_u : b * Real.sqrt 2 < Real.sqrt 2 / 2 :=
    lin_lt1 (mul_lt_mul_of_pos_right hb.2 sqrt_two_pos) 1 one_pos (le_of_eq (by ring1))
  by_cases hsign : y ≤ 0
  · left
    rw [abs_of_nonpos hsign] at habs_y
    exact ⟨lin_lt3 habs_y hbs_u.le sqrt_two_bounds.2.le (1 / 2) (1 / 2) (1 / 4)
      (by norm_num1) (by norm_num1) (by norm_num1)
          (by unfold y; exact eq_nn (27233 / 5000000) (by norm_num1) (by ring1)), hb_hi⟩
  · right
    have hpy : 0 < y := lt_of_not_ge hsign
    have ha_lo : 13 / 100 < a := by
      by_cases hb1 : b < 91 / 200
      · have hx1 := c_ub hb1 (show (3 - 2 * Real.sqrt 2) * (91 / 200 * Real.sqrt 2 + 1) ^ 2 =
          12043 / 20000 - 981 / 10000 * Real.sqrt 2 by
          linear_combination ((3 - 2 * Real.sqrt 2) * (8281 / 40000) - 91 / 50) * hsq2)
        have hy1 := sq_lt_sq.mp (show (628 / 1000 : ℝ) ^ 2 < y ^ 2 from
          lin_lt3 hx1 hscaled sqrt_two_bounds.2.le 1 1 (99019 / 10000)
            one_pos zero_le_one (by norm_num1)
                (eq_nn (804427 / 12500000000) (by norm_num1) (by ring1)))
        rw [abs_of_pos (by norm_num1), abs_of_pos hpy] at hy1
        have hbs0 := mul_lt_mul'' hb_hi0 sqrt_two_bounds.1 (by norm_num1) (by norm_num1)
        exact lin_lt2 hy1 hbs0.le (1 / 2) (1 / 2) (by norm_num1) (by norm_num1)
          (by unfold y; exact eq_nn (306869 / 4000000000) (by norm_num1) (by ring1))
      · by_cases hb2 : b < 47 / 100
        · have hx2 := c_ub hb2 (show (3 - 2 * Real.sqrt 2) * (47 / 100 * Real.sqrt 2 + 1) ^ 2 =
            2827 / 5000 - 159 / 2500 * Real.sqrt 2 by
            linear_combination ((3 - 2 * Real.sqrt 2) * (2209 / 10000) - 47 / 25) * hsq2)
          have hy2 := sq_lt_sq.mp (show (618 / 1000 : ℝ) ^ 2 < y ^ 2 from
            lin_lt3 hx2 hscaled sqrt_two_bounds.2.le 1 1 (24841 / 2500)
              one_pos zero_le_one (by norm_num1)
                  (eq_nn (1512453 / 3125000000) (by norm_num1) (by ring1)))
          rw [abs_of_pos (by norm_num1), abs_of_pos hpy] at hy2
          have hbs1 := mul_le_mul (not_lt.mp hb1) sqrt_two_bounds.1.le (by norm_num1)
            (le_trans (by norm_num1) (not_lt.mp hb1))
          exact lin_lt2 hy2 hbs1 (1 / 2) (1 / 2) (by norm_num1) (by norm_num1)
            (by unfold y; exact eq_nn (586857 / 800000000) (by norm_num1) (by ring1))
        · rw [abs_of_pos hpy] at habs_y
          have hbs2 := mul_le_mul (not_lt.mp hb2) sqrt_two_bounds.1.le (by norm_num1)
            (le_trans (by norm_num1) (not_lt.mp hb2))
          exact lin_lt2 habs_y hbs2 (1 / 2) (1 / 2) (by norm_num1) (by norm_num1)
            (by unfold y; exact eq_nn (536069 / 400000000) (by norm_num1) (by ring1))
    exact ⟨ha_lo, lin_lt3 hnr2 hbs_u.le sqrt_two_bounds.2.le 1 1 (1 / 2)
      one_pos zero_le_one (by norm_num1) (eq_nn (7233 / 2500000) (by norm_num1) (by ring1)), hb_hi⟩

private lemma bad_phase_six_boxes {a b : ℝ}
    (ha : -1 / 2 < a ∧ a < 1 / 2) (hb : -1 / 2 < b ∧ b < 1 / 2)
    (hbad : minimaxBound ^ 2 ≤ phaseDistSq a b) :
    let m0 : ℤ := nearInt (a - b * Real.sqrt 2)
    (m0 = 0 ∧ a < -21 / 50 ∧ -3 / 50 < b ∧ b < 3 / 50) ∨
    (m0 = 0 ∧ 21 / 50 < a ∧ -3 / 50 < b ∧ b < 3 / 50) ∨
    (m0 = -1 ∧ a < -11 / 25 ∧ 11 / 25 < b) ∨
    (m0 = 1 ∧ 11 / 25 < a ∧ b < -11 / 25) ∨
    (m0 = -1 ∧ 13 / 100 < a ∧ a < 21 / 100 ∧ 11 / 25 < b) ∨
    (m0 = 1 ∧ -21 / 100 < a ∧ a < -13 / 100 ∧ b < -11 / 25) := by
  intro m0
  unfold phaseDistSq at hbad
  rw [minimaxBound_sq] at hbad
  change (10 - 5 * Real.sqrt 2) / 4 ≤
    (1 - Real.sqrt 2 / 2) * (b - (m0 : ℝ) / Real.sqrt 2) ^ 2 +
      (2 + Real.sqrt 2) / 4 * (2 * a - b * Real.sqrt 2 - (m0 : ℝ)) ^ 2 at hbad
  have hsq2 := sq_sqrt_two
  set ga : ℝ := b * Real.sqrt 2 - a + (m0 : ℝ)
  have hga1 : -1 / 2 < ga :=
    lin_lt1 (nearInt_lt (a - b * Real.sqrt 2)) 1 one_pos (le_of_eq (by unfold ga m0; ring1))
  have hga2 : ga ≤ 1 / 2 :=
    lin_le1 (nearInt_le (a - b * Real.sqrt 2)) 1 zero_le_one (le_of_eq (by unfold ga m0; ring1))
  have hmcases : m0 = -1 ∨ m0 = 0 ∨ m0 = 1 := by
    have hb1 : -1 < b * Real.sqrt 2 :=
      lin_lt2 (mul_lt_mul_of_pos_right hb.1 sqrt_two_pos) sqrt_two_bounds.2.le
        1 (1 / 2) one_pos (by norm_num1) (eq_nn (732233 / 2500000) (by norm_num1) (by ring1))
    have hb2 : b * Real.sqrt 2 < 1 :=
      lin_lt2 (mul_lt_mul_of_pos_right hb.2 sqrt_two_pos) sqrt_two_bounds.2.le
        1 (1 / 2) one_pos (by norm_num1) (eq_nn (732233 / 2500000) (by norm_num1) (by ring1))
    have hlo : (-2 : ℤ) < m0 := by
      exact_mod_cast (show (-2 : ℝ) < (m0 : ℝ) from
        lin_lt3 hga1 ha.1.le hb2.le 1 1 1 one_pos zero_le_one zero_le_one
          (le_of_eq (by unfold ga; ring1)))
    have hhi : m0 < 2 := by
      exact_mod_cast (show (m0 : ℝ) < 2 from
        lin_lt3 ha.2 hb1.le hga2 1 1 1 one_pos zero_le_one zero_le_one
          (le_of_eq (by unfold ga; ring1)))
    omega
  have hscaled : 15 - 10 * Real.sqrt 2 ≤
      (3 - 2 * Real.sqrt 2) * (b * Real.sqrt 2 - (m0 : ℝ)) ^ 2 + (a - ga) ^ 2 := by
    have hmul : (b - (m0 : ℝ) / Real.sqrt 2) * Real.sqrt 2 = b * Real.sqrt 2 - (m0 : ℝ) := by
      rw [sub_mul, div_mul_cancel₀ _ sqrt_two_ne_zero]
    have hx : (b * Real.sqrt 2 - (m0 : ℝ)) ^ 2 = 2 * (b - (m0 : ℝ) / Real.sqrt 2) ^ 2 := by
      rw [← hmul, mul_pow, hsq2]; ring1
    have hy : 2 * a - b * Real.sqrt 2 - (m0 : ℝ) = a - ga := by unfold ga; ring1
    have h1 : 2 * (2 - Real.sqrt 2) *
        ((1 - Real.sqrt 2 / 2) * (b - (m0 : ℝ) / Real.sqrt 2) ^ 2 +
          (2 + Real.sqrt 2) / 4 * (a - ga) ^ 2) =
        (3 - 2 * Real.sqrt 2) * (b * Real.sqrt 2 - (m0 : ℝ)) ^ 2 + (a - ga) ^ 2 := by
      rw [hx]; set U := (b - (m0 : ℝ) / Real.sqrt 2) ^ 2; set V := (a - ga) ^ 2
      ring_nf; rw [hsq2]; ring1
    have h2 : 2 * (2 - Real.sqrt 2) * ((10 - 5 * Real.sqrt 2) / 4) = 15 - 10 * Real.sqrt 2 := by
      ring_nf; rw [hsq2]; ring1
    rw [hy] at hbad
    have hm := mul_le_mul_of_nonneg_left hbad
      (s2u_lt 2 two_pos (eq_nn (732233 / 625000) (by norm_num1) (by ring1)) : (0 : ℝ) < 2 * (2 -
          Real.sqrt 2)).le
    rwa [h1, h2] at hm
  have hc : 0 < 3 - 2 * Real.sqrt 2 := s2u_lt 2 two_pos
      (eq_nn (107233 / 625000) (by norm_num1) (by ring1))
  have hx_half : (3 - 2 * Real.sqrt 2) * (Real.sqrt 2 / 2 + 1) ^ 2 = 1 / 2 := by
    ring_nf; simp only [hsq2, show Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 by rw [pow_succ, hsq2]]; ring1
  have hprod25 : (3 - 2 * Real.sqrt 2) * (11 / 25 * Real.sqrt 2 + 1) ^ 2 =
      401 / 625 - 84 / 625 * Real.sqrt 2 := by
    ring_nf; simp only [sqrt_two_pows.1, sqrt_two_pows.2.1]; ring1
  rcases hmcases with hm | hm | hm
  · -- m0 = -1: yields C3 or C5
    have hm' : (m0 : ℝ) = -1 := by simp only [hm, Int.cast_neg, Int.cast_one]
    rw [hm'] at hscaled
    have hsub : a - ga = 2 * a - b * Real.sqrt 2 + 1 := by unfold ga; rw [hm']; ring1
    rw [hsub] at hscaled
    rcases bad_phase_box_neg1 ha hb hm hscaled with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hm, h1, h2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hm, h1, h2, h3⟩))))
  · -- m0 = 0: yields C1 or C2
    have hm' : (m0 : ℝ) = 0 := by simp only [hm, Int.cast_zero]
    rw [hm', sub_zero] at hscaled
    have hga_def : ga = b * Real.sqrt 2 - a := by unfold ga; rw [hm']; ring1
    have hcoef : (3 - 2 * Real.sqrt 2) * (b * Real.sqrt 2) ^ 2 =
        (6 - 4 * Real.sqrt 2) * b ^ 2 := by rw [mul_pow, hsq2]; ring1
    rw [hcoef] at hscaled
    have h48 : (0 : ℝ) < 8 - 4 * Real.sqrt 2 := s2u_lt 4 (by norm_num1)
        (eq_nn (732233 / 312500) (by norm_num1) (by ring1))
    have h350 : 1 + (3 / 50 : ℝ) * ((8 - 4 * Real.sqrt 2) * (3 / 50) - 2 * Real.sqrt 2) <
        15 - 10 * Real.sqrt 2 :=
      s2u_lt (6166 / 625) (by norm_num1) (eq_nn (7474339 / 390625000) (by norm_num1) (by ring1))
    have hb_kill : ∀ t : ℝ, 3 / 50 ≤ t → t < 1 / 2 →
        1 + t * ((8 - 4 * Real.sqrt 2) * t - 2 * Real.sqrt 2) < 15 - 10 * Real.sqrt 2 := by
      intro t ht1 ht2
      have hdiff : t * ((8 - 4 * Real.sqrt 2) * t - 2 * Real.sqrt 2) -
          (3 / 50) * ((8 - 4 * Real.sqrt 2) * (3 / 50) - 2 * Real.sqrt 2) =
          (t - 3 / 50) * ((8 - 4 * Real.sqrt 2) * (t + 3 / 50) - 2 * Real.sqrt 2) := by ring1
      have hfac : (8 - 4 * Real.sqrt 2) * (t + 3 / 50) - 2 * Real.sqrt 2 < 0 :=
        lin_lt2 (mul_lt_mul_of_pos_left (show t + 3 / 50 < 14 / 25 from
            lin_lt1 ht2 1 one_pos (le_of_eq (by ring1))) h48)
          sqrt_two_bounds.1.le 1 (106 / 25) one_pos (by norm_num1)
              (eq_nn (37906631 / 25000000) (by norm_num1) (by ring1))
      have h2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1) hfac.le
      rw [← hdiff] at h2
      exact lin_lt2 h350 h2 1 1 one_pos zero_le_one (le_of_eq (by ring1))
    have hag_eq : a - ga = 2 * a - b * Real.sqrt 2 := by rw [hga_def]; ring1
    have hb_abs : -3 / 50 < b ∧ b < 3 / 50 := by
      constructor
      · by_contra hle
        have hy2 : (a - ga) ^ 2 < (1 + b * Real.sqrt 2) ^ 2 := by
          rw [hag_eq]
          exact sq_lt_of_bounds (lin_lt1 ha.1 2 two_pos (le_of_eq (by ring1)))
            (lin_lt1 hga1 2 two_pos (le_of_eq (by rw [hga_def]; ring1)))
        have hpoly : (6 - 4 * Real.sqrt 2) * b ^ 2 + (1 + b * Real.sqrt 2) ^ 2 =
            1 + (-b) * ((8 - 4 * Real.sqrt 2) * (-b) - 2 * Real.sqrt 2) := by
          linear_combination b ^ 2 * hsq2
        have hsum := lt_of_le_of_lt hscaled (add_lt_add_of_le_of_lt le_rfl hy2)
        rw [hpoly] at hsum
        exact not_lt_of_gt hsum (hb_kill (-b)
          (lin_le1 (not_lt.mp hle) 1 zero_le_one (le_of_eq (by ring1)))
          (lin_lt1 hb.1 1 one_pos (le_of_eq (by ring1))))
      · by_contra hge
        have hy2 : (a - ga) ^ 2 ≤ (1 - b * Real.sqrt 2) ^ 2 := by
          rw [hag_eq]
          exact sq_le_of_bounds
            (lin_le1 hga2 2 zero_le_two (le_of_eq (by rw [hga_def]; ring1)))
            (lin_le1 ha.2.le 2 zero_le_two (le_of_eq (by ring1)))
        have hpoly : (6 - 4 * Real.sqrt 2) * b ^ 2 + (1 - b * Real.sqrt 2) ^ 2 =
            1 + b * ((8 - 4 * Real.sqrt 2) * b - 2 * Real.sqrt 2) := by
          linear_combination b ^ 2 * hsq2
        have hsum := le_trans hscaled (add_le_add le_rfl hy2)
        rw [hpoly] at hsum
        exact not_lt_of_ge hsum (hb_kill b (not_lt.mp hge) hb.2)
    have hy_lo : (925 / 1000 : ℝ) ^ 2 < (a - ga) ^ 2 := by
      have hb2 : b ^ 2 < (3 / 50 : ℝ) ^ 2 :=
        sq_lt_of_bounds (by simpa only [neg_div] using hb_abs.1) hb_abs.2
      have hm : (6 - 4 * Real.sqrt 2) * b ^ 2 < (6 - 4 * Real.sqrt 2) * (3 / 50) ^ 2 :=
        mul_lt_mul_of_pos_left hb2 (s2u_lt 4 (by norm_num1)
            (eq_nn (107233 / 312500) (by norm_num1) (by ring1)))
      exact lin_lt3 hm hscaled sqrt_two_bounds.2.le 1 1 (6241 / 625)
        one_pos zero_le_one (by norm_num1) (eq_nn (3136487 / 3125000000) (by norm_num1) (by ring1))
    have habs_y : 925 / 1000 < |a - ga| := by
      have := sq_lt_sq.mp hy_lo; rwa [abs_of_pos (by norm_num1)] at this
    have hbs1 : -(3 / 50 : ℝ) * Real.sqrt 2 < b * Real.sqrt 2 :=
      mul_lt_mul_of_pos_right (by simpa only [neg_div] using hb_abs.1) sqrt_two_pos
    have hbs2 : b * Real.sqrt 2 < 3 / 50 * Real.sqrt 2 :=
      mul_lt_mul_of_pos_right hb_abs.2 sqrt_two_pos
    by_cases hsign : a - ga ≤ 0
    · left
      rw [abs_of_nonpos hsign, hag_eq] at habs_y
      exact ⟨hm, lin_lt3 habs_y hbs2.le sqrt_two_bounds.2.le (1 / 2) (1 / 2) (3 / 100)
        (by norm_num1) (by norm_num1) (by norm_num1)
            (eq_nn (9199 / 125000000) (by norm_num1) (by ring1)), hb_abs.1, hb_abs.2⟩
    · right; left
      rw [abs_of_pos (lt_of_not_ge hsign), hag_eq] at habs_y
      exact ⟨hm, lin_lt3 habs_y hbs1.le sqrt_two_bounds.2.le (1 / 2) (1 / 2) (3 / 100)
        (by norm_num1) (by norm_num1) (by norm_num1)
            (eq_nn (9199 / 125000000) (by norm_num1) (by ring1)), hb_abs.1, hb_abs.2⟩
  · -- m0 = 1: reduce to m0 = -1 by negating (a, b)
    have hm' : (m0 : ℝ) = 1 := by simp only [hm, Int.cast_one]
    rw [hm'] at hscaled
    by_cases heq : a - b * Real.sqrt 2 = 1 / 2
    · have ha_eq : a = b * Real.sqrt 2 + 1 / 2 := by linear_combination heq
      have hbs_neg : b * Real.sqrt 2 < 0 := by
        have h := ha.2; rw [ha_eq] at h; exact lin_lt1 h 1 one_pos (le_of_eq (by ring1))
      have hb223 : b < -223 / 500 := by
        by_contra hge
        have hge' : -(223 / 500 : ℝ) ≤ b := by simpa only [neg_div] using not_lt.mp hge
        have hbs_ge := mul_le_mul_of_nonneg_right hge' sqrt_two_pos.le
        have hsq1 : (b * Real.sqrt 2 - 1) ^ 2 ≤ (223 / 500 * Real.sqrt 2 + 1) ^ 2 :=
          sq_le_of_bounds (lin_le1 hbs_ge 1 zero_le_one (le_of_eq (by ring1)))
            (lin_le2 hbs_neg.le sqrt_two_pos.le 1 (223 / 500) zero_le_one (by norm_num1)
              (eq_nn 2 (by norm_num1) (by ring1)))
        have hsq2b : (a - ga) ^ 2 ≤ 2 * (223 / 500 : ℝ) ^ 2 := by
          have hag : a - ga = b * Real.sqrt 2 := by unfold ga; rw [hm', ha_eq]; ring1
          rw [hag, mul_pow, hsq2, mul_comm]
          have hb_neg : b < 0 := by
            by_contra hbn
            exact not_le_of_gt hbs_neg (mul_nonneg (not_lt.mp hbn) sqrt_two_pos.le)
          exact mul_le_mul_of_nonneg_left
            (sq_le_of_bounds hge' (le_trans hb_neg.le (by norm_num1))) zero_le_two
        have hid223 : (3 - 2 * Real.sqrt 2) * (223 / 500 * Real.sqrt 2 + 1) ^ 2 +
            2 * (223 / 500 : ℝ) ^ 2 = 31979 / 31250 - 7479 / 62500 * Real.sqrt 2 := by
          ring_nf; simp only [sqrt_two_pows.1, sqrt_two_pows.2.1]; ring1
        have hsum := le_trans hscaled (add_le_add (mul_le_mul_of_nonneg_left hsq1 hc.le) hsq2b)
        rw [hid223] at hsum
        exact not_lt_of_ge hsum (s2u_lt (617521 / 62500) (by norm_num1)
            (eq_nn (294254393 / 78125000000) (by norm_num1) (by ring1)))
      have ha_lo : -21 / 100 < a := by
        rw [ha_eq]
        exact lin_lt2 (mul_lt_mul_of_pos_right hb.1 sqrt_two_pos) sqrt_two_bounds.2.le
          1 (1 / 2) one_pos (by norm_num1) (eq_nn (7233 / 2500000) (by norm_num1) (by ring1))
      have ha_hi : a < -13 / 100 := by
        rw [ha_eq]
        exact lin_lt2 (mul_lt_mul_of_pos_right hb223 sqrt_two_pos) sqrt_two_bounds.1.le
          1 (223 / 500) one_pos (by norm_num1)
              (eq_nn (739221 / 1000000000) (by norm_num1) (by ring1))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨hm, ha_lo, ha_hi, lt_trans hb223 (by norm_num1)⟩))))
    have hmn : nearInt (-a - (-b) * Real.sqrt 2) = -1 := by
      have hnr := nearInt_eq_iff.mp (show nearInt (a - b * Real.sqrt 2) = 1 from hm)
      push_cast at hnr
      have hstrict : 1 / 2 < a - b * Real.sqrt 2 :=
        lt_of_le_of_ne (lin_le1 hnr.1 1 zero_le_one (le_of_eq (by ring1))) (Ne.symm heq)
      rw [nearInt_eq_iff]; push_cast
      exact ⟨lin_le1 hnr.2.le 1 zero_le_one (le_of_eq (by ring1)),
        lin_lt1 hstrict 1 one_pos (le_of_eq (by ring1))⟩
    have hsc_n : 15 - 10 * Real.sqrt 2 ≤
        (3 - 2 * Real.sqrt 2) * ((-b) * Real.sqrt 2 - (-1)) ^ 2 +
          (2 * (-a) - (-b) * Real.sqrt 2 + 1) ^ 2 := by
      have h1 : ((-b) * Real.sqrt 2 - (-1)) ^ 2 = (b * Real.sqrt 2 - 1) ^ 2 := by ring1
      have h2 : (2 * (-a) - (-b) * Real.sqrt 2 + 1) ^ 2 = (a - ga) ^ 2 := by
        unfold ga; rw [hm']; ring1
      rw [h1, h2]; exact hscaled
    rcases bad_phase_box_neg1 ⟨lin_lt1 ha.2 1 one_pos (le_of_eq (by ring1)),
          lin_lt1 ha.1 1 one_pos (le_of_eq (by ring1))⟩
        ⟨lin_lt1 hb.2 1 one_pos (le_of_eq (by ring1)),
          lin_lt1 hb.1 1 one_pos (le_of_eq (by ring1))⟩ hmn hsc_n with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hm,
        lin_lt1 h1 1 one_pos (le_of_eq (by ring1)),
        lin_lt1 h2 1 one_pos (le_of_eq (by ring1))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hm,
        lin_lt1 h2 1 one_pos (le_of_eq (by ring1)),
        lin_lt1 h1 1 one_pos (le_of_eq (by ring1)),
        lin_lt1 h3 1 one_pos (le_of_eq (by ring1))⟩))))

private lemma bad_cap_wing {x y b : ℝ} (hb : -1 / 2 < b ∧ b < 1 / 2)
    (hx : x = (Real.sqrt 2 - 1) * (b * Real.sqrt 2 + 1))
    (hylin : |y| < (1 + Real.sqrt 2) * x - 1)
    (hsum : 15 - 10 * Real.sqrt 2 ≤ x ^ 2 + y ^ 2) :
    1 / Real.sqrt 2 - 31 / 1000 < x ∧ x < 1 / Real.sqrt 2 ∧
      598 / 1000 < |y| ∧ |y| < (1 + Real.sqrt 2) * x - 1 := by
  have hsq2 := sq_sqrt_two
  have hinv : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    field_simp [sqrt_two_ne_zero]; rw [hsq2]
  have hxpos : 0 < x := by
    rw [hx]; exact mul_pos (by linarith [sqrt_two_bounds.1])
      (by linarith [mul_lt_mul_of_pos_right hb.1 sqrt_two_pos, sqrt_two_bounds.2])
  have hxlt : x < 1 / Real.sqrt 2 := by
    rw [hx, hinv]
    have hid : (Real.sqrt 2 - 1) * (Real.sqrt 2 / 2 + 1) = Real.sqrt 2 / 2 := by
      linear_combination (1 / 2) * hsq2
    linarith [mul_lt_mul_of_pos_left
      (show b * Real.sqrt 2 + 1 < Real.sqrt 2 / 2 + 1 by
        linarith [mul_lt_mul_of_pos_right hb.2 sqrt_two_pos])
      (show 0 < Real.sqrt 2 - 1 from s2l_lt 1 one_pos
          (eq_nn (828427 / 2000000) (by norm_num1) (by ring1)))]
  have hxlo : 1 / Real.sqrt 2 - 31 / 1000 < x := by
    rw [hinv]; by_contra hle; push Not at hle
    have hyb : |y| < (1 + Real.sqrt 2) * (Real.sqrt 2 / 2 - 31 / 1000) - 1 := by
      linarith [mul_le_mul_of_nonneg_left hle (show 0 ≤ 1 + Real.sqrt 2 by positivity)]
    have hy2 : y ^ 2 < ((1 + Real.sqrt 2) * (Real.sqrt 2 / 2 - 31 / 1000) - 1) ^ 2 := by
      rw [← sq_abs]; exact pow_lt_pow_left₀ hyb (abs_nonneg y) two_ne_zero
    have hx2 := pow_le_pow_left₀ (le_of_lt hxpos) hle 2
    have hexp : (Real.sqrt 2 / 2 - 31 / 1000) ^ 2 +
        ((1 + Real.sqrt 2) * (Real.sqrt 2 / 2 - 31 / 1000) - 1) ^ 2 =
        235461 / 250000 - 30039 / 500000 * Real.sqrt 2 := by
      linear_combination (1 / 4 * Real.sqrt 2 ^ 2 + 469 / 1000 * Real.sqrt 2 -
        61039 / 1000000) * hsq2
    linarith [sqrt_two_bounds.1, sqrt_two_bounds.2]
  have hylo : 598 / 1000 < |y| := by
    have hx2 : x ^ 2 < 1 / 2 := by
      have h1 := pow_lt_pow_left₀ hxlt (le_of_lt hxpos) two_ne_zero
      rwa [one_div, inv_pow, hsq2, ← one_div] at h1
    have h3 := sq_lt_sq.mp (show (598 / 1000 : ℝ) ^ 2 < y ^ 2 by linarith [sqrt_two_bounds.2])
    rwa [abs_of_pos (by norm_num1)] at h3
  exact ⟨hxlo, hxlt, hylo, hylin⟩

private lemma bad_normalized_cap (g : ℤ × ℤ) (hg : IsBad g) :
    let x : ℝ := ((symGridG g).1 - (symGridH (stripBijection g)).1) / Real.cos (Real.pi / 8)
    let y : ℝ := ((symGridG g).2 - (symGridH (stripBijection g)).2) / Real.cos (Real.pi / 8)
    (|x| < 31 / 1000 ∧ 925 / 1000 < |y| ∧ |y| < 1 - (1 + Real.sqrt 2) * |x|) ∨
    (1 / Real.sqrt 2 - 31 / 1000 < |x| ∧ |x| < 1 / Real.sqrt 2 ∧
      598 / 1000 < |y| ∧ |y| < (1 + Real.sqrt 2) * |x| - 1) := by
  intro x y
  have hc := cos_pi_div_eight_pos
  have hd := strip_disp_eq g
  have hx : x = (Real.sqrt 2 - 1) * (phaseB g * Real.sqrt 2 - (phaseM0 g : ℝ)) := by
    unfold x; rw [hd.1, sin_eq_tan_mul_cos]; field_simp [ne_of_gt hc]
  have hy : y = 2 * phaseA g - phaseB g * Real.sqrt 2 - (phaseM0 g : ℝ) := by
    unfold y; rw [hd.2]; field_simp [ne_of_gt hc]
  have hnorm : x ^ 2 + y ^ 2 ≥ 15 - 10 * Real.sqrt 2 := by
    have h1 : (x ^ 2 + y ^ 2) * Real.cos (Real.pi / 8) ^ 2 =
        planeDist (symGridG g) (symGridH (stripBijection g)) ^ 2 := by
      rw [planeDist_sq]; unfold x y; field_simp [ne_of_gt hc]
    have h2 : minimaxBound ^ 2 ≤ planeDist (symGridG g) (symGridH (stripBijection g)) ^ 2 := by
      have := (isBad_iff_phaseDistSq g).mp hg
      rwa [strip_dist_sq_eq_phaseDistSq]
    rw [cos_pi_div_eight_sq] at h1
    rw [minimaxBound_sq] at h2
    have h3 : (15 - 10 * Real.sqrt 2) * ((2 + Real.sqrt 2) / 4) = (10 - 5 * Real.sqrt 2) / 4 := by
      linear_combination -((5 : ℝ) / 2) * sq_sqrt_two
    exact le_of_mul_le_mul_right (by linarith) (by positivity : (0 : ℝ) < (2 + Real.sqrt 2) / 4)
  have ha := phaseA_mem g
  have hb := phaseB_mem g
  have hga := phaseGa_mem g
  have hsq2 := sq_sqrt_two
  have hinv : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := div_sqrt_two_one
  have hmul_id : (1 + Real.sqrt 2) * (Real.sqrt 2 - 1) = 1 := by linear_combination hsq2
  rcases phaseM0_cases g with hm | hm | hm
  · right
    have hm' : (phaseM0 g : ℝ) = -1 := by simp only [hm, Int.cast_neg, Int.cast_one]
    rw [hm'] at hx hy hga
    have hxpos : 0 < x := by
      rw [hx]
      exact mul_pos (s2l_lt 1 one_pos (eq_nn (828427 / 2000000) (by norm_num1) (by ring1)))
        (lin_lt2 (mul_lt_mul_of_pos_right hb.1 sqrt_two_pos) sqrt_two_bounds.2.le
          1 (1 / 2) one_pos (by norm_num1) (eq_nn (732233 / 2500000) (by norm_num1) (by ring1)))
    have hxlt : x < 1 / Real.sqrt 2 := by
      rw [hx, hinv]
      have hid : (Real.sqrt 2 - 1) * (Real.sqrt 2 / 2 + 1) = Real.sqrt 2 / 2 := by
        linear_combination ((1 : ℝ) / 2) * hsq2
      have hblt : phaseB g * Real.sqrt 2 - -1 < Real.sqrt 2 / 2 + 1 :=
        lin_lt1 (mul_lt_mul_of_pos_right hb.2 sqrt_two_pos) 1 one_pos (le_of_eq (by ring1))
      exact lt_of_lt_of_eq (mul_lt_mul_of_pos_left hblt
        (s2l_lt 1 one_pos (eq_nn (828427 / 2000000) (by norm_num1) (by ring1)))) hid
    have hylin : |y| < (1 + Real.sqrt 2) * x - 1 := by
      have h1 : (1 + Real.sqrt 2) * x - 1 = phaseB g * Real.sqrt 2 := by
        rw [hx, ← mul_assoc, hmul_id]; ring1
      rw [h1, abs_lt, hy]
      exact ⟨lin_lt1 ha.1 2 two_pos (le_of_eq (by ring1)),
        lin_lt1 hga.1 2 two_pos (le_of_eq (by ring1))⟩
    have hxlo : 1 / Real.sqrt 2 - 31 / 1000 < x := by
      rw [hinv]
      by_contra hle; push Not at hle
      have hyb : |y| < (1 + Real.sqrt 2) * (Real.sqrt 2 / 2 - 31 / 1000) - 1 := by
        have := mul_le_mul_of_nonneg_left hle (show 0 ≤ 1 + Real.sqrt 2 by positivity)
        linarith
      have hy2 : y ^ 2 < ((1 + Real.sqrt 2) * (Real.sqrt 2 / 2 - 31 / 1000) - 1) ^ 2 := by
        rw [← sq_abs]
        exact pow_lt_pow_left₀ hyb (abs_nonneg y) two_ne_zero
      have hx2 : x ^ 2 ≤ (Real.sqrt 2 / 2 - 31 / 1000) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hxpos) hle 2
      have hexp : (Real.sqrt 2 / 2 - 31 / 1000) ^ 2 +
          ((1 + Real.sqrt 2) * (Real.sqrt 2 / 2 - 31 / 1000) - 1) ^ 2 =
          235461 / 250000 - 30039 / 500000 * Real.sqrt 2 := by
        linear_combination (1 / 4 * Real.sqrt 2 ^ 2 + 469 / 1000 * Real.sqrt 2 -
          61039 / 1000000) * hsq2
      exact not_lt_of_ge hnorm (lt_trans (lt_of_lt_of_eq (add_lt_add_of_le_of_lt hx2 hy2) hexp)
        (show 235461 / 250000 - 30039 / 500000 * Real.sqrt 2 < 15 - 10 * Real.sqrt 2 from
          s2u_lt (4969961 / 500000) (by norm_num1)
              (eq_nn (614452913 / 625000000000) (by norm_num1) (by ring1))))
    have hylo : 598 / 1000 < |y| := by
      have hx2 : x ^ 2 < 1 / 2 := by
        have h1 := pow_lt_pow_left₀ hxlt (le_of_lt hxpos) two_ne_zero
        rwa [one_div, inv_pow, hsq2, ← one_div] at h1
      have hy2 : (598 / 1000 : ℝ) ^ 2 < y ^ 2 :=
        lin_lt3 hx2 hnorm sqrt_two_bounds.2.le 1 1 10 one_pos zero_le_one (by norm_num1)
          (eq_nn (13 / 50000) (by norm_num1) (by ring1))
      have h3 := sq_lt_sq.mp hy2
      rwa [abs_of_pos (by norm_num1)] at h3
    rw [abs_of_pos hxpos]
    exact ⟨hxlo, hxlt, hylo, hylin⟩
  · left
    have hm' : (phaseM0 g : ℝ) = 0 := by simp only [hm, Int.cast_zero]
    rw [hm', sub_zero] at hx hy
    rw [hm', add_zero] at hga
    have hylin : |y| < 1 - (1 + Real.sqrt 2) * |x| := by
      have hax : (1 + Real.sqrt 2) * |x| = |phaseB g| * Real.sqrt 2 := by
        rw [hx, abs_mul, abs_of_pos (by linarith [sqrt_two_bounds.1]), ← mul_assoc, hmul_id,
          one_mul,
          abs_mul, abs_of_pos sqrt_two_pos]
      rw [hax, abs_lt, hy]
      rcases le_or_gt 0 (phaseB g) with hbp | hbn
      · rw [abs_of_nonneg hbp]
        exact ⟨lin_lt1 hga.2 2 two_pos (le_of_eq (by ring1)),
          lin_lt1 ha.2 2 two_pos (le_of_eq (by ring1))⟩
      · rw [abs_of_neg hbn]
        exact ⟨lin_lt1 ha.1 2 two_pos (le_of_eq (by ring1)),
          lin_lt1 hga.1 2 two_pos (le_of_eq (by ring1))⟩
    have hxhi : |x| < 31 / 1000 := by
      by_contra hge; push Not at hge
      have h1 : |x| < 42 / 100 := by
        have : (1 + Real.sqrt 2) * |x| < 1 := by linarith [abs_nonneg y]
        have : (1 + 14142135 / 10000000) * |x| < (1 + Real.sqrt 2) * |x| :=
          mul_lt_mul_of_pos_right (by linarith [sqrt_two_bounds.1]) (by linarith)
        linarith
      have hy2 : y ^ 2 < (1 - (1 + Real.sqrt 2) * |x|) ^ 2 := by
        rw [← sq_abs]; exact pow_lt_pow_left₀ hylin (abs_nonneg y) two_ne_zero
      have hexp : x ^ 2 + (1 - (1 + Real.sqrt 2) * |x|) ^ 2 =
          1 - |x| * (2 + 2 * Real.sqrt 2 - (4 + 2 * Real.sqrt 2) * |x|) := by
        rw [← sq_abs x]; ring_nf; rw [hsq2]; ring1
      have hstep : 31 / 1000 * (2 + 2 * Real.sqrt 2 - (4 + 2 * Real.sqrt 2) * (31 / 1000)) ≤
          |x| * (2 + 2 * Real.sqrt 2 - (4 + 2 * Real.sqrt 2) * |x|) := by
        have hd : |x| * (2 + 2 * Real.sqrt 2 - (4 + 2 * Real.sqrt 2) * |x|) -
            31 / 1000 * (2 + 2 * Real.sqrt 2 - (4 + 2 * Real.sqrt 2) * (31 / 1000)) =
            (|x| - 31 / 1000) *
              (2 + 2 * Real.sqrt 2 - (4 + 2 * Real.sqrt 2) * (|x| + 31 / 1000)) := by ring1
        have hpos2 : 0 < 2 + 2 * Real.sqrt 2 - (4 + 2 * Real.sqrt 2) * (|x| + 31 / 1000) :=
          lin_lt2 (mul_lt_mul''
            (show 4 + 2 * Real.sqrt 2 < 7 from s2u_lt 2 two_pos
                (eq_nn (107233 / 625000) (by norm_num1) (by ring1)))
            (show |x| + 31 / 1000 < 451 / 1000 from lin_lt1 h1 1 one_pos (le_of_eq (by ring1)))
            (by positivity) (by positivity))
            sqrt_two_bounds.1.le 1 2 one_pos zero_le_two
                (eq_nn (1671427 / 1000000) (by norm_num1) (by ring1))
        exact lin_le1 (mul_nonneg (sub_nonneg.mpr hge) hpos2.le) 1 zero_le_one
          (by linear_combination -1 * hd)
      have hbd := lt_of_le_of_lt hnorm (lt_of_lt_of_eq (add_lt_add_of_le_of_lt le_rfl hy2) hexp)
      have hbd2 : 15 - 10 * Real.sqrt 2 <
          1 - 31 / 1000 * (2 + 2 * Real.sqrt 2 - (4 + 2 * Real.sqrt 2) * (31 / 1000)) :=
        lin_lt2 hbd hstep 1 1 one_pos zero_le_one (le_of_eq (by ring1))
      exact not_lt_of_gt hbd2
        (s2u_lt (4969961 / 500000) (by norm_num1)
            (eq_nn (614452913 / 625000000000) (by norm_num1) (by ring1)))
    have hylo : 925 / 1000 < |y| := by
      have hx2 : x ^ 2 < (31 / 1000 : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_lt_pow_left₀ hxhi (abs_nonneg x) two_ne_zero
      have hy2 : (925 / 1000 : ℝ) ^ 2 < y ^ 2 :=
        lin_lt3 hx2 hnorm sqrt_two_bounds.2.le 1 1 10 one_pos zero_le_one (by norm_num1)
          (eq_nn (639 / 500000) (by norm_num1) (by ring1))
      have h3 := sq_lt_sq.mp hy2; rwa [abs_of_pos (by norm_num1)] at h3
    exact ⟨hxhi, hylo, hylin⟩
  · right -- reduce to bad_cap_wing via (-x, -b)
    have hm' : (phaseM0 g : ℝ) = 1 := by simp only [hm, Int.cast_one]
    rw [hm'] at hx hy hga
    have hxneg : x < 0 := by
      rw [hx]; exact mul_neg_of_pos_of_neg (by linarith [sqrt_two_bounds.1])
        (by linarith [mul_lt_mul_of_pos_right hb.2 sqrt_two_pos, sqrt_two_bounds.2])
    have hylin : |y| < (1 + Real.sqrt 2) * (-x) - 1 := by
      have h1 : (1 + Real.sqrt 2) * (-x) - 1 = -phaseB g * Real.sqrt 2 := by
        rw [hx]; linear_combination (1 - phaseB g * Real.sqrt 2) * hsq2
      rw [h1, abs_lt, hy]
      exact ⟨lin_lt1 hga.2 2 two_pos (le_of_eq (by ring1)),
        lin_lt1 ha.2 2 two_pos (le_of_eq (by ring1))⟩
    rw [abs_of_neg hxneg]
    exact bad_cap_wing (b := -phaseB g)
      ⟨lin_lt1 hb.2 1 one_pos (le_of_eq (by ring1)),
       lin_lt1 hb.1 1 one_pos (le_of_eq (by ring1))⟩
      (by rw [hx]; ring1) hylin (by rwa [neg_sq])

private lemma pq_filter {p q : ℤ} (hp : |p| ≤ 9) (hq : |q| ≤ 9)
    (hax : |(p + q : ℝ) - (q : ℝ) * Real.sqrt 2| < 62 / 1000 ∨
      Real.sqrt 2 - 62 / 1000 < |(p + q : ℝ) - (q : ℝ) * Real.sqrt 2| ∧
        |(p + q : ℝ) - (q : ℝ) * Real.sqrt 2| < Real.sqrt 2 ∨
      Real.sqrt 2 / 2 - 62 / 1000 < |(p + q : ℝ) - (q : ℝ) * Real.sqrt 2| ∧
        |(p + q : ℝ) - (q : ℝ) * Real.sqrt 2| < Real.sqrt 2 / 2 + 31 / 1000) :
    (p = 0 ∧ q = 0) ∨ (p = 1 ∧ q = 4) ∨ (p = -1 ∧ q = -4) ∨
    (p = 4 ∧ q = 8) ∨ (p = -4 ∧ q = -8) ∨ (p = 3 ∧ q = 9) ∨ (p = -3 ∧ q = -9) := by
  have hlt : |(p + q : ℝ) - (q : ℝ) * Real.sqrt 2| < Real.sqrt 2 := by
    rcases hax with h0 | ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith [sqrt_two_bounds.1]
  have herr : |(10000000 * ((p : ℝ) + q) - 14142135 * (q : ℝ)) -
      10000000 * ((p + q : ℝ) - (q : ℝ) * Real.sqrt 2)| ≤ 9 := by
    have heq : (10000000 * ((p : ℝ) + q) - 14142135 * (q : ℝ)) -
        10000000 * ((p + q : ℝ) - (q : ℝ) * Real.sqrt 2) =
        (q : ℝ) * (10000000 * Real.sqrt 2 - 14142135) := by ring1
    have hpos_d : 0 < 10000000 * Real.sqrt 2 - 14142135 :=
      s2l_lt 10000000 (by norm_num1) (le_of_eq (by ring1))
    have hlt_d : 10000000 * Real.sqrt 2 - 14142135 < 1 :=
      s2u_lt 10000000 (by norm_num1) (le_of_eq (by ring1))
    rw [heq, abs_mul, abs_of_pos hpos_d]
    have hq' : |(q : ℝ)| ≤ 9 := by exact_mod_cast hq
    have := mul_le_mul hq' (le_of_lt hlt_d) (le_of_lt hpos_d) (by norm_num1)
    linarith
  set D : ℤ := 10000000 * (p + q) - 14142135 * q
  have hDr : (D : ℝ) = 10000000 * ((p : ℝ) + q) - 14142135 * (q : ℝ) := by
    unfold D; push_cast; ring1
  have htri1 : |(D : ℝ)| ≤ 10000000 * |(p + q : ℝ) - (q : ℝ) * Real.sqrt 2| + 9 := by
    have h := abs_add_le
      ((D : ℝ) - 10000000 * ((p + q : ℝ) - (q : ℝ) * Real.sqrt 2))
      (10000000 * ((p + q : ℝ) - (q : ℝ) * Real.sqrt 2))
    simp only [sub_add_cancel, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10000000)] at h
    rw [← hDr] at herr; linarith
  have htri2 : 10000000 * |(p + q : ℝ) - (q : ℝ) * Real.sqrt 2| ≤ |(D : ℝ)| + 9 := by
    have h := abs_add_le
      (10000000 * ((p + q : ℝ) - (q : ℝ) * Real.sqrt 2) - (D : ℝ)) (D : ℝ)
    rw [← hDr, abs_sub_comm] at herr
    simp only [sub_add_cancel, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10000000)] at h
    linarith
  have hDmax : -14142146 < D ∧ D < 14142146 := by
    have h := abs_lt.mp (show |(D : ℝ)| < 14142146 by linarith [sqrt_two_bounds.2])
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  have hDcases : (-620010 < D ∧ D < 620010) ∨ (D < -13522125 ∨ 13522125 < D) ∨
      (D < -6451057 ∨ 6451057 < D) ∧ (-7381078 < D ∧ D < 7381078) := by
    have to_or : ∀ (m : ℤ), (m : ℝ) < |(D : ℝ)| → D < -m ∨ m < D := fun m hm => by
      rcases lt_abs.mp hm with h1 | h2
      · right; exact_mod_cast h1
      · left; exact_mod_cast (by linarith : (D : ℝ) < -m)
    rcases hax with h0 | ⟨h1, _⟩ | ⟨h1, h2⟩
    · left
      have h := abs_lt.mp (show |(D : ℝ)| < 620010 by linarith)
      exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    · right; left; exact to_or 13522125 (by push_cast; linarith [sqrt_two_bounds.1])
    · right; right
      have h := abs_lt.mp (show |(D : ℝ)| < 7381078 by linarith [sqrt_two_bounds.2])
      exact ⟨to_or 6451057 (by push_cast; linarith [sqrt_two_bounds.1]),
        by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  dsimp only [D] at hDmax hDcases
  rcases abs_le.mp hq with ⟨hq1, hq2⟩
  rcases abs_le.mp hp with ⟨hp1, hp2⟩
  clear * - hq1 hq2 hp1 hp2 hDmax hDcases hlt
  interval_cases q
  · right; right; right; right; right; right
    exact ⟨by omega, rfl⟩
  · right; right; right; right; left
    exact ⟨by omega, rfl⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · right; right; left
    exact ⟨by omega, rfl⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso
    obtain rfl : p = 1 := by omega
    push_cast at hlt
    exact lt_irrefl (Real.sqrt 2) (by
      simpa only [add_neg_cancel, zero_sub, neg_one_mul, neg_neg,
        abs_of_pos sqrt_two_pos] using hlt)
  · left
    exact ⟨by omega, rfl⟩
  · exfalso
    obtain rfl : p = -1 := by omega
    push_cast at hlt
    exact lt_irrefl (Real.sqrt 2) (by
      simpa only [neg_add_cancel, zero_sub, one_mul, abs_neg,
        abs_of_pos sqrt_two_pos] using hlt)
  · exfalso; omega
  · exfalso; omega
  · right; left
    exact ⟨by omega, rfl⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · right; right; right; left
    exact ⟨by omega, rfl⟩
  · right; right; right; right; right; left
    exact ⟨by omega, rfl⟩

private lemma bad_pair_cap_diff {x1 y1 x2 y2 : ℝ}
    (hc1 : (|x1| < 31 / 1000 ∧ 925 / 1000 < |y1| ∧ |y1| < 1 - (1 + Real.sqrt 2) * |x1|) ∨
      (1 / Real.sqrt 2 - 31 / 1000 < |x1| ∧ |x1| < 1 / Real.sqrt 2 ∧ 598 / 1000 < |y1| ∧
        |y1| < (1 + Real.sqrt 2) * |x1| - 1))
    (hc2 : (|x2| < 31 / 1000 ∧ 925 / 1000 < |y2| ∧ |y2| < 1 - (1 + Real.sqrt 2) * |x2|) ∨
      (1 / Real.sqrt 2 - 31 / 1000 < |x2| ∧ |x2| < 1 / Real.sqrt 2 ∧ 598 / 1000 < |y2| ∧
        |y2| < (1 + Real.sqrt 2) * |x2| - 1)) :
    (|x2 - x1| < 62 / 1000 ∧
      (|y2 - y1| < 75 / 1000 ∨ 1850 / 1000 < |y2 - y1| ∧ |y2 - y1| < 2)) ∨
    ((|x2 - x1| < 62 / 1000 ∨
        Real.sqrt 2 - 62 / 1000 < |x2 - x1| ∧ |x2 - x1| < Real.sqrt 2) ∧
      (|y2 - y1| < 110 / 1000 ∨
        1196 / 1000 < |y2 - y1| ∧ |y2 - y1| < Real.sqrt 2)) ∨
    (Real.sqrt 2 / 2 - 62 / 1000 < |x2 - x1| ∧ |x2 - x1| < Real.sqrt 2 / 2 + 31 / 1000 ∧
      (217 / 1000 < |y2 - y1| ∧ |y2 - y1| < 402 / 1000 ∨
        1523 / 1000 < |y2 - y1| ∧ |y2 - y1| < (1 + Real.sqrt 2) * |x2 - x1|)) := by
  have hinv : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := div_sqrt_two_one
  have hid2 : (1 + Real.sqrt 2) * (Real.sqrt 2 / 2) - 1 = Real.sqrt 2 / 2 := by
    ring_nf; rw [sq_sqrt_two]; ring1
  have abs_diff_cases : ∀ a b : ℝ,
      (0 ≤ a * b → |b - a| = |(|b| - |a|)|) ∧ (a * b < 0 → |b - a| = |b| + |a|) := by
    intro a b; constructor <;> intro hs
    · rcases lt_trichotomy a 0 with ha | rfl | ha
      · have hb : b ≤ 0 := by
          by_contra hbp; exact not_lt_of_ge hs (mul_neg_of_neg_of_pos ha (not_le.mp hbp))
        rw [abs_of_neg ha, abs_of_nonpos hb, show -b - -a = -(b - a) by ring, abs_neg]
      · simp only [sub_zero, abs_zero, abs_abs]
      · have hb : 0 ≤ b := by
          by_contra hbn; exact not_lt_of_ge hs (mul_neg_of_pos_of_neg ha (not_le.mp hbn))
        rw [abs_of_pos ha, abs_of_nonneg hb]
    · rcases lt_trichotomy a 0 with ha | rfl | ha
      · have hb : 0 < b := by
          by_contra hbn
          exact not_le_of_gt hs (mul_nonneg_of_nonpos_of_nonpos ha.le (not_lt.mp hbn))
        rw [abs_of_neg ha, abs_of_pos hb, abs_of_pos (sub_pos.mpr (lt_trans ha hb))]; ring1
      · simp only [zero_mul, lt_self_iff_false] at hs
      · have hb : b < 0 := by
          by_contra hbp; exact not_le_of_gt hs (mul_nonneg ha.le (not_lt.mp hbp))
        rw [abs_of_pos ha, abs_of_neg hb, abs_of_neg (sub_neg.mpr (lt_trans hb ha))]; ring1
  have abs_sub_le_abs : ∀ a b : ℝ, |b| - |a| ≤ |b - a| := fun a b =>
    abs_sub_abs_le_abs_sub b a
  have h1p : 0 < 1 + Real.sqrt 2 := by positivity
  have hs1p : 0 ≤ 1 + Real.sqrt 2 := h1p.le
  rcases hc1 with ⟨hx1, hy1, hl1⟩ | ⟨hx1a, hx1b, hy1, hl1⟩ <;>
    rcases hc2 with ⟨hx2, hy2, hl2⟩ | ⟨hx2a, hx2b, hy2, hl2⟩
  · left
    have hax1 : |x2 - x1| < 62 / 1000 :=
      lt_of_le_of_lt (abs_sub x2 x1) (lin_lt2 hx2 hx1.le 1 1 one_pos zero_le_one
        (le_of_eq (by ring1)))
    have hy1u : |y1| < 1 :=
      lin_lt2 hl1 (mul_nonneg hs1p (abs_nonneg x1)) 1 1 one_pos zero_le_one (le_of_eq (by ring1))
    have hy2u : |y2| < 1 :=
      lin_lt2 hl2 (mul_nonneg hs1p (abs_nonneg x2)) 1 1 one_pos zero_le_one (le_of_eq (by ring1))
    refine ⟨hax1, ?_⟩
    rcases le_or_gt 0 (y1 * y2) with hys | hys
    · left; rw [(abs_diff_cases y1 y2).1 hys, abs_lt]
      exact ⟨lin_lt2 hy2 hy1u.le 1 1 one_pos zero_le_one (le_of_eq (by ring1)),
        lin_lt2 hy2u hy1.le 1 1 one_pos zero_le_one (le_of_eq (by ring1))⟩
    · right; rw [(abs_diff_cases y1 y2).2 hys]
      exact ⟨lin_lt2 hy2 hy1.le 1 1 one_pos zero_le_one (le_of_eq (by ring1)),
        lin_lt2 hy2u hy1u.le 1 1 one_pos zero_le_one (le_of_eq (by ring1))⟩
  · right; right
    rw [hinv] at hx2a hx2b
    have hax1 : Real.sqrt 2 / 2 - 62 / 1000 < |x2 - x1| :=
      lin_lt3 hx2a hx1.le (abs_sub_le_abs x1 x2) 1 1 1 one_pos zero_le_one zero_le_one
        (le_of_eq (by ring1))
    have hax2 : |x2 - x1| < Real.sqrt 2 / 2 + 31 / 1000 :=
      lt_of_le_of_lt (abs_sub x2 x1) (add_lt_add hx2b hx1)
    have hy1u : |y1| < 1 :=
      lin_lt2 hl1 (mul_nonneg hs1p (abs_nonneg x1)) 1 1 one_pos zero_le_one (le_of_eq (by ring1))
    have hy2u : |y2| < Real.sqrt 2 / 2 :=
      lt_of_lt_of_eq (lt_trans hl2 (sub_lt_sub_right (mul_lt_mul_of_pos_left hx2b h1p) 1)) hid2
    refine ⟨hax1, hax2, ?_⟩
    rcases le_or_gt 0 (y1 * y2) with hys | hys
    · left; rw [(abs_diff_cases y1 y2).1 hys,
        abs_of_neg (lin_lt3 hy2u hy1.le sqrt_two_bounds.2.le 1 1 (1 / 2) one_pos zero_le_one
          (by norm_num1) (eq_nn (544733 / 2500000) (by norm_num1) (by ring1)))]
      exact ⟨lin_lt3 hy1 hy2u.le sqrt_two_bounds.2.le 1 1 (1 / 2) one_pos zero_le_one
          (by norm_num1) (eq_nn (2233 / 2500000) (by norm_num1) (by ring1)),
        lin_lt2 hy1u hy2.le 1 1 one_pos zero_le_one (le_of_eq (by ring1))⟩
    · right; rw [(abs_diff_cases y1 y2).2 hys]
      refine ⟨lin_lt2 hy2 hy1.le 1 1 one_pos zero_le_one (le_of_eq (by ring1)), ?_⟩
      exact lin_lt3 hl2 hl1.le (mul_le_mul_of_nonneg_left (abs_sub_le_abs x1 x2) hs1p)
        1 1 1 one_pos zero_le_one zero_le_one (le_of_eq (by ring1))
  · right; right
    rw [hinv] at hx1a hx1b
    have hsub : |x1| - |x2| ≤ |x2 - x1| := by rw [abs_sub_comm]; exact abs_sub_le_abs x2 x1
    have hax1 : Real.sqrt 2 / 2 - 62 / 1000 < |x2 - x1| :=
      lin_lt3 hx1a hx2.le hsub 1 1 1 one_pos zero_le_one zero_le_one (le_of_eq (by ring1))
    have hax2 : |x2 - x1| < Real.sqrt 2 / 2 + 31 / 1000 :=
      lt_of_le_of_lt (abs_sub x2 x1)
        (lin_lt2 hx2 hx1b.le 1 1 one_pos zero_le_one (le_of_eq (by ring1)))
    have hy2u : |y2| < 1 :=
      lin_lt2 hl2 (mul_nonneg hs1p (abs_nonneg x2)) 1 1 one_pos zero_le_one (le_of_eq (by ring1))
    have hy1u : |y1| < Real.sqrt 2 / 2 :=
      lt_of_lt_of_eq (lt_trans hl1 (sub_lt_sub_right (mul_lt_mul_of_pos_left hx1b h1p) 1)) hid2
    refine ⟨hax1, hax2, ?_⟩
    rcases le_or_gt 0 (y1 * y2) with hys | hys
    · left; rw [(abs_diff_cases y1 y2).1 hys,
        abs_of_pos (lin_lt3 hy2 hy1u.le sqrt_two_bounds.2.le 1 1 (1 / 2) one_pos zero_le_one
          (by norm_num1) (eq_nn (544733 / 2500000) (by norm_num1) (by ring1)))]
      exact ⟨lin_lt3 hy2 hy1u.le sqrt_two_bounds.2.le 1 1 (1 / 2) one_pos zero_le_one
          (by norm_num1) (eq_nn (2233 / 2500000) (by norm_num1) (by ring1)),
        lin_lt2 hy2u hy1.le 1 1 one_pos zero_le_one (le_of_eq (by ring1))⟩
    · right; rw [(abs_diff_cases y1 y2).2 hys]
      refine ⟨lin_lt2 hy2 hy1.le 1 1 one_pos zero_le_one (le_of_eq (by ring1)), ?_⟩
      exact lin_lt3 hl2 hl1.le (mul_le_mul_of_nonneg_left hsub hs1p)
        1 1 1 one_pos zero_le_one zero_le_one (le_of_eq (by ring1))
  · right; left
    rw [hinv] at hx1a hx1b hx2a hx2b
    have hy1u : |y1| < Real.sqrt 2 / 2 :=
      lt_of_lt_of_eq (lt_trans hl1 (sub_lt_sub_right (mul_lt_mul_of_pos_left hx1b h1p) 1)) hid2
    have hy2u : |y2| < Real.sqrt 2 / 2 :=
      lt_of_lt_of_eq (lt_trans hl2 (sub_lt_sub_right (mul_lt_mul_of_pos_left hx2b h1p) 1)) hid2
    refine ⟨?_, ?_⟩
    · rcases le_or_gt 0 (x1 * x2) with hxs | hxs
      · left; rw [(abs_diff_cases x1 x2).1 hxs, abs_lt]
        exact ⟨lin_lt2 hx2a hx1b.le 1 1 one_pos zero_le_one
            (eq_nn (31 / 1000) (by norm_num1) (by ring1)),
          lin_lt2 hx2b hx1a.le 1 1 one_pos zero_le_one
              (eq_nn (31 / 1000) (by norm_num1) (by ring1))⟩
      · right; rw [(abs_diff_cases x1 x2).2 hxs]
        exact ⟨lin_lt2 hx2a hx1a.le 1 1 one_pos zero_le_one (le_of_eq (by ring1)),
          lin_lt2 hx2b hx1b.le 1 1 one_pos zero_le_one (le_of_eq (by ring1))⟩
    · rcases le_or_gt 0 (y1 * y2) with hys | hys
      · left; rw [(abs_diff_cases y1 y2).1 hys, abs_lt]
        exact ⟨lin_lt3 hy2 hy1u.le sqrt_two_bounds.2.le 1 1 (1 / 2) one_pos zero_le_one
            (by norm_num1) (eq_nn (2233 / 2500000) (by norm_num1) (by ring1)),
          lin_lt3 hy2u hy1.le sqrt_two_bounds.2.le 1 1 (1 / 2) one_pos zero_le_one
            (by norm_num1) (eq_nn (2233 / 2500000) (by norm_num1) (by ring1))⟩
      · right; rw [(abs_diff_cases y1 y2).2 hys]
        exact ⟨lin_lt2 hy2 hy1.le 1 1 one_pos zero_le_one (le_of_eq (by ring1)),
          lin_lt2 hy2u hy1u.le 1 1 one_pos zero_le_one (le_of_eq (by ring1))⟩

private lemma bad_pair_bound9 {di dj dk dm : ℤ}
    (hsmall : max |di| |dj| ≤ 3 ∨ max |dk| |dm| ≤ 3)
    (hdist : planeDist (symGridG (di, dj)) (symGridH (dk, dm)) < 2) :
    |di - dk| ≤ 9 ∧ |dj + dm| ≤ 9 ∧ |di + dk| ≤ 9 ∧ |dj - dm| ≤ 9 ∧ |dj| ≤ 6 ∧ |dm| ≤ 6 := by
  have hnormG : planeDist (symGridG (di, dj)) (0, 0) =
      Real.sqrt ((di : ℝ) ^ 2 + (dj : ℝ) ^ 2) := by
    unfold planeDist symGridG; congr 1
    linear_combination ((di : ℝ) ^ 2 + (dj : ℝ) ^ 2) * Real.sin_sq_add_cos_sq (Real.pi / 8)
  have hnormH : planeDist (symGridH (dk, dm)) (0, 0) =
      Real.sqrt ((dk : ℝ) ^ 2 + (dm : ℝ) ^ 2) := by
    unfold planeDist symGridH; congr 1
    linear_combination ((dk : ℝ) ^ 2 + (dm : ℝ) ^ 2) * Real.sin_sq_add_cos_sq (Real.pi / 8)
  have six_of_sq : ∀ {a b : ℤ}, (a : ℝ) ^ 2 + (b : ℝ) ^ 2 < 49 → |a| ≤ 6 := by
    intro a b h
    have h1 : |a| < 7 := by
      have hr := sq_lt_sq.mp (show (a : ℝ) ^ 2 < (7 : ℝ) ^ 2 by linarith [sq_nonneg (b : ℝ)])
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 7), ← Int.cast_abs] at hr
      exact (Int.cast_lt (R := ℝ)).mp (by simpa only [Int.cast_ofNat] using hr)
    omega
  have norm3 : ∀ {a b : ℤ}, |a| ≤ 3 → |b| ≤ 3 →
      Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) < 43 / 10 := by
    intro a b ha hb
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 43 / 10)]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    have ha2 : (a : ℝ) ^ 2 ≤ 3 ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)]; exact_mod_cast ha)
    have hb2 : (b : ℝ) ^ 2 ≤ 3 ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)]; exact_mod_cast hb)
    linarith
  rcases hsmall with hG | hH
  · have hdi : |di| ≤ 3 := le_trans (le_max_left _ _) hG
    have hdj : |dj| ≤ 3 := le_trans (le_max_right _ _) hG
    have hnG : planeDist (symGridG (di, dj)) (0, 0) < 43 / 10 := hnormG ▸ norm3 hdi hdj
    have hsym : planeDist (symGridH (dk, dm)) (symGridG (di, dj)) =
        planeDist (symGridG (di, dj)) (symGridH (dk, dm)) := by
      unfold planeDist; congr 1; ring1
    have hnH : Real.sqrt ((dk : ℝ) ^ 2 + (dm : ℝ) ^ 2) < Real.sqrt ((63 / 10 : ℝ) ^ 2) := by
      rw [Real.sqrt_sq (by norm_num1), ← hnormH]
      linarith [planeDist_triangle (symGridH (dk, dm)) (symGridG (di, dj)) (0, 0)]
    have hsqH : (dk : ℝ) ^ 2 + (dm : ℝ) ^ 2 < 49 := by
      linarith [(Real.sqrt_lt_sqrt_iff (by positivity)).mp hnH]
    have := abs_le.mp hdi; have := abs_le.mp hdj
    have := abs_le.mp (six_of_sq hsqH)
    have := abs_le.mp (six_of_sq (by linarith : (dm : ℝ) ^ 2 + (dk : ℝ) ^ 2 < 49))
    exact ⟨abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩,
      abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩,
      abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩
  · have hdk : |dk| ≤ 3 := le_trans (le_max_left _ _) hH
    have hdm : |dm| ≤ 3 := le_trans (le_max_right _ _) hH
    have hnH : planeDist (symGridH (dk, dm)) (0, 0) < 43 / 10 := hnormH ▸ norm3 hdk hdm
    have hnG : Real.sqrt ((di : ℝ) ^ 2 + (dj : ℝ) ^ 2) < Real.sqrt ((63 / 10 : ℝ) ^ 2) := by
      rw [Real.sqrt_sq (by norm_num1), ← hnormG]
      linarith [planeDist_triangle (symGridG (di, dj)) (symGridH (dk, dm)) (0, 0)]
    have hsqG : (di : ℝ) ^ 2 + (dj : ℝ) ^ 2 < 49 := by
      linarith [(Real.sqrt_lt_sqrt_iff (by positivity)).mp hnG]
    have := abs_le.mp (six_of_sq hsqG)
    have := abs_le.mp (six_of_sq (by linarith : (dj : ℝ) ^ 2 + (di : ℝ) ^ 2 < 49))
    have := abs_le.mp hdk; have := abs_le.mp hdm
    exact ⟨abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩,
      abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩,
      abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩

private lemma bad_pair_separation_core {g1 g2 : ℤ × ℤ}
    (h1 : IsBad g1) (h2 : IsBad g2) (hne : g1 ≠ g2) :
    4 ≤ max |g1.1 - g2.1| |g1.2 - g2.2| ∧
    4 ≤ max |(stripBijection g1).1 - (stripBijection g2).1|
            |(stripBijection g1).2 - (stripBijection g2).2| := by
  by_contra hnot
  have hsmall : max |g2.1 - g1.1| |g2.2 - g1.2| ≤ 3 ∨
      max |(stripBijection g2).1 - (stripBijection g1).1|
          |(stripBijection g2).2 - (stripBijection g1).2| ≤ 3 := by
    rw [abs_sub_comm g2.1, abs_sub_comm g2.2,
      abs_sub_comm (stripBijection g2).1, abs_sub_comm (stripBijection g2).2]
    omega
  set di : ℤ := g2.1 - g1.1
  set dj : ℤ := g2.2 - g1.2
  set dk : ℤ := (stripBijection g2).1 - (stripBijection g1).1
  set dm : ℤ := (stripBijection g2).2 - (stripBijection g1).2
  set x1 : ℝ := ((symGridG g1).1 - (symGridH (stripBijection g1)).1) / Real.cos (Real.pi / 8)
  set y1 : ℝ := ((symGridG g1).2 - (symGridH (stripBijection g1)).2) / Real.cos (Real.pi / 8)
  set x2 : ℝ := ((symGridG g2).1 - (symGridH (stripBijection g2)).1) / Real.cos (Real.pi / 8)
  set y2 : ℝ := ((symGridG g2).2 - (symGridH (stripBijection g2)).2) / Real.cos (Real.pi / 8)
  set p : ℤ := di - dk
  set q : ℤ := dj + dm
  set u : ℤ := di + dk
  set v : ℤ := dj - dm
  have hc := cos_pi_div_eight_pos
  have hdx : x2 - x1 = ((p : ℝ) + (q : ℝ)) - (q : ℝ) * Real.sqrt 2 := by
    unfold x1 x2 p q di dj dk dm
    simp only [symGridG, symGridH, sin_eq_tan_mul_cos]
    push_cast; field_simp [ne_of_gt hc]; ring1
  have hdy : y2 - y1 = ((v : ℝ) - (u : ℝ)) + (u : ℝ) * Real.sqrt 2 := by
    unfold y1 y2 u v di dj dk dm
    simp only [symGridG, symGridH, sin_eq_tan_mul_cos]
    push_cast; field_simp [ne_of_gt hc]; ring1
  have hinv : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := div_sqrt_two_one
  have hc1 := bad_normalized_cap g1 h1
  have hc2 := bad_normalized_cap g2 h2
  change (|x1| < _ ∧ _) ∨ _ at hc1
  change (|x2| < _ ∧ _) ∨ _ at hc2
  -- Bound |di|, |dj|, |dk|, |dm| <= 6 from Euclidean distance < 2
  have hdist_diff : planeDist (symGridG (di, dj)) (symGridH (dk, dm)) < 2 := by
    have hs1 := (stripBijection_strict_upper_and_sharp.1 g1)
    have hs2' := (stripBijection_strict_upper_and_sharp.1 g2)
    have hsb : stripBound ≤ 1 := Real.cos_le_one _
    rw [planeDist_lt_iff (by norm_num1)]
    have hsum : ((symGridG (di, dj)).1 - (symGridH (dk, dm)).1) ^ 2 +
        ((symGridG (di, dj)).2 - (symGridH (dk, dm)).2) ^ 2 =
        ((x2 - x1) * Real.cos (Real.pi / 8)) ^ 2 +
          ((y2 - y1) * Real.cos (Real.pi / 8)) ^ 2 := by
      unfold x1 x2 y1 y2 di dj dk dm
      simp only [symGridG, symGridH]
      push_cast; field_simp [ne_of_gt hc]; ring1
    have hd1 : (x1 * Real.cos (Real.pi / 8)) ^ 2 + (y1 * Real.cos (Real.pi / 8)) ^ 2 < 1 := by
      have ht := (planeDist_lt_iff (by norm_num : (0 : ℝ) ≤ 1)).mp (lt_of_lt_of_le hs1 hsb)
      unfold x1 y1; simpa only [div_mul_cancel₀ _ (ne_of_gt hc), one_pow] using ht
    have hd2 : (x2 * Real.cos (Real.pi / 8)) ^ 2 + (y2 * Real.cos (Real.pi / 8)) ^ 2 < 1 := by
      have ht := (planeDist_lt_iff (by norm_num : (0 : ℝ) ≤ 1)).mp (lt_of_lt_of_le hs2' hsb)
      unfold x2 y2; simpa only [div_mul_cancel₀ _ (ne_of_gt hc), one_pow] using ht
    rw [hsum]
    linarith [sq_nonneg ((x2 + x1) * Real.cos (Real.pi / 8)),
      sq_nonneg ((y2 + y1) * Real.cos (Real.pi / 8))]
  have hb9 := bad_pair_bound9 hsmall hdist_diff
  have hbound9 : |p| ≤ 9 ∧ |q| ≤ 9 ∧ |u| ≤ 9 ∧ |v| ≤ 9 :=
    ⟨hb9.1, hb9.2.1, hb9.2.2.1, hb9.2.2.2.1⟩
  have hdj6 := abs_le.mp hb9.2.2.2.2.1; have hdm6 := abs_le.mp hb9.2.2.2.2.2
  set ax : ℝ := |x2 - x1|
  set ay : ℝ := |y2 - y1|
  have hax_eq : ax = |(p + q : ℝ) - (q : ℝ) * Real.sqrt 2| := by unfold ax; rw [hdx]
  have hay_eq : ay = |(v - u : ℝ) + (u : ℝ) * Real.sqrt 2| := by unfold ay; rw [hdy]
  have hpair := bad_pair_cap_diff hc1 hc2
  change (ax < _ ∧ _) ∨ _ at hpair
  have hax_disj : |(p + q : ℝ) - (q : ℝ) * Real.sqrt 2| < 62 / 1000 ∨
      Real.sqrt 2 - 62 / 1000 < |(p + q : ℝ) - (q : ℝ) * Real.sqrt 2| ∧
        |(p + q : ℝ) - (q : ℝ) * Real.sqrt 2| < Real.sqrt 2 ∨
      Real.sqrt 2 / 2 - 62 / 1000 < |(p + q : ℝ) - (q : ℝ) * Real.sqrt 2| ∧
        |(p + q : ℝ) - (q : ℝ) * Real.sqrt 2| < Real.sqrt 2 / 2 + 31 / 1000 := by
    rw [← hax_eq]
    rcases hpair with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h1, h2, _⟩
    · exact Or.inl h
    · rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
  have hpq := pq_filter hbound9.1 hbound9.2.1 hax_disj
  have hrel : u = 2 * di - p ∧ v = 2 * dj - q ∧ di - dk = p ∧ dj + dm = q :=
    ⟨by omega, by omega, rfl, rfl⟩
  have hay_nn : 0 ≤ ay := abs_nonneg _
  clear_value p q u v
  clear hc1 hc2 hdist_diff hb9
  -- Unified integer helper ruling out |(b - a) + a * sqrt 2| in (lo/1000, hi/1000) for |a| <= 9
  have uv_band_false : ∀ (a b lo hi : ℤ), |a| ≤ 9 →
      (lo : ℝ) / 1000 < |(b - a : ℝ) + (a : ℝ) * Real.sqrt 2| →
      |(b - a : ℝ) + (a : ℝ) * Real.sqrt 2| < (hi : ℝ) / 1000 →
      (10000 * lo - 10 < 10000000 * b + 4142135 * a ∧
        10000000 * b + 4142135 * a < 10000 * hi + 10) ∨
      (-10000 * hi - 10 < 10000000 * b + 4142135 * a ∧
        10000000 * b + 4142135 * a < -10000 * lo + 10) := by
    intro a b lo hi ha hlo hhi
    have herr : |(10000000 * (b : ℝ) + 4142135 * (a : ℝ)) -
        10000000 * ((b - a : ℝ) + (a : ℝ) * Real.sqrt 2)| ≤ 9 := by
      have heq : (10000000 * (b : ℝ) + 4142135 * (a : ℝ)) -
          10000000 * ((b - a : ℝ) + (a : ℝ) * Real.sqrt 2) =
          -(a : ℝ) * (10000000 * Real.sqrt 2 - 14142135) := by ring1
      have hd0 : 0 < 10000000 * Real.sqrt 2 - 14142135 :=
        s2l_lt 10000000 (by norm_num1) (le_of_eq (by ring1))
      rw [heq, abs_mul, abs_neg, abs_of_pos hd0]
      have ha' : |(a : ℝ)| ≤ 9 := by exact_mod_cast ha
      have hd1 : 10000000 * Real.sqrt 2 - 14142135 ≤ 1 :=
        (s2u_lt 10000000 (by norm_num1) (le_of_eq (by ring1))).le
      simpa only [mul_one] using mul_le_mul ha' hd1 hd0.le (by norm_num1)
    have he := abs_le.mp herr
    have hhi' := abs_lt.mp hhi
    rcases lt_abs.mp hlo with hpos | hneg
    · left
      exact ⟨(Int.cast_lt (R := ℝ)).mp (by
          push_cast; exact lin_lt2 hpos he.1 10000000 1
            (by norm_num1) zero_le_one (eq_nn 1 (by norm_num1) (by ring1))),
        (Int.cast_lt (R := ℝ)).mp (by
          push_cast; exact lin_lt2 hhi'.2 he.2 10000000 1
            (by norm_num1) zero_le_one (eq_nn 1 (by norm_num1) (by ring1)))⟩
    · right
      exact ⟨(Int.cast_lt (R := ℝ)).mp (by
          push_cast; exact lin_lt2 hhi'.1 he.1 10000000 1
            (by norm_num1) zero_le_one (eq_nn 1 (by norm_num1) (by ring1))),
        (Int.cast_lt (R := ℝ)).mp (by
          push_cast; exact lin_lt2 hneg he.2 10000000 1
            (by norm_num1) zero_le_one (eq_nn 1 (by norm_num1) (by ring1)))⟩
  have hu9 := abs_le.mp hbound9.2.2.1
  have hv9 := abs_le.mp hbound9.2.2.2
  have kill_14 : (p = 1 ∧ q = 4) ∨ (p = -1 ∧ q = -4) → False := fun hpq1 => by
    have h45 : (0 : ℝ) < 4 * Real.sqrt 2 - 5 := s2l_lt 4 (by norm_num1)
        (eq_nn (328427 / 500000) (by norm_num1) (by ring1))
    have h3s : (0 : ℝ) < 3 - Real.sqrt 2 := s2u_lt 1 (by norm_num1)
        (eq_nn (1982233 / 1250000) (by norm_num1) (by ring1))
    have hax_val : ax = 4 * Real.sqrt 2 - 5 := by
      rw [hax_eq]
      rcases hpq1 with ⟨hp1, hq1⟩ | ⟨hp1, hq1⟩ <;> rw [hp1, hq1] <;> push_cast
      · rw [show (1 + 4 : ℝ) - 4 * Real.sqrt 2 = -(4 * Real.sqrt 2 - 5) by ring, abs_neg,
          abs_of_pos h45]
      · rw [show (-1 + -4 : ℝ) - -4 * Real.sqrt 2 = 4 * Real.sqrt 2 - 5 by ring, abs_of_pos h45]
    have hid : (1 + Real.sqrt 2) * (4 * Real.sqrt 2 - 5) = 3 - Real.sqrt 2 := by
      ring_nf; rw [sq_sqrt_two]; ring1
    have hab : 217 / 1000 < ay ∧ ay < 402 / 1000 ∨
        1523 / 1000 < ay ∧ ay < 1586 / 1000 ∧ ay < 3 - Real.sqrt 2 := by
      rcases hpair with ⟨h, _⟩ | ⟨h | ⟨h, _⟩, _⟩ | ⟨_, _, h | ⟨h1, h2⟩⟩
      · rw [hax_val] at h
        exact (not_lt_of_gt (s2l_lt 4 (by norm_num1)
            (eq_nn (297427 / 500000) (by norm_num1) (by ring1))) h).elim
      · change ax < _ at h; rw [hax_val] at h
        exact (not_lt_of_gt (s2l_lt 4 (by norm_num1)
            (eq_nn (297427 / 500000) (by norm_num1) (by ring1))) h).elim
      · change _ < ax at h; rw [hax_val] at h
        exact (not_lt_of_gt (s2u_lt 3 (by norm_num1)
            (eq_nn (869199 / 1250000) (by norm_num1) (by ring1))) h).elim
      · exact Or.inl h
      · change ay < (1 + Real.sqrt 2) * ax at h2
        rw [hax_val, hid] at h2
        exact Or.inr ⟨h1, lt_trans h2 (s2l_lt 1 (by norm_num1)
            (eq_nn (427 / 2000000) (by norm_num1) (by ring1))), h2⟩
    have hu7 : -7 ≤ u ∧ u ≤ 7 := by
      rcases hpq1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hsmall with h | h <;>
        (have := abs_le.mp (max_le_iff.mp h).1; omega)
    have hnuv : ¬(u = -1 ∧ v = 2) ∧ ¬(u = 1 ∧ v = -2) := by
      refine ⟨fun ⟨hu, hv⟩ => ?_, fun ⟨hu, hv⟩ => ?_⟩
      · rw [hay_eq, hu, hv] at hab; push_cast at hab
        rw [show (2 - -1 : ℝ) + -1 * Real.sqrt 2 = 3 - Real.sqrt 2 by ring, abs_of_pos h3s] at hab
        rcases hab with ⟨_, h⟩ | ⟨_, _, h⟩
        · exact not_lt_of_gt (s2u_lt 1 (by norm_num1)
              (eq_nn (1479733 / 1250000) (by norm_num1) (by ring1))) h
        · exact lt_irrefl _ h
      · rw [hay_eq, hu, hv] at hab; push_cast at hab
        rw [show (-2 - 1 : ℝ) + 1 * Real.sqrt 2 = -(3 - Real.sqrt 2) by ring, abs_neg,
          abs_of_pos h3s] at hab
        rcases hab with ⟨_, h⟩ | ⟨_, _, h⟩
        · exact not_lt_of_gt (s2u_lt 1 (by norm_num1)
              (eq_nn (1479733 / 1250000) (by norm_num1) (by ring1))) h
        · exact lt_irrefl _ h
    rw [hay_eq] at hab
    have hpar : u % 2 ≠ 0 ∧ v % 2 = 0 := by rcases hpq1 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have hint := hab.imp (fun h => uv_band_false u v 217 402 hbound9.2.2.1 h.1 h.2)
      (fun h => uv_band_false u v 1523 1586 hbound9.2.2.1 h.1 h.2.1)
    rcases hu7 with ⟨hu1, hu2⟩
    clear * - hu1 hu2 hv9 hnuv hpar hint
    interval_cases u <;> omega
  have kill_48 : (p = 4 ∧ q = 8) ∨ (p = -4 ∧ q = -8) → False := fun hpq4 => by
    have h128 : (0 : ℝ) < 12 - 8 * Real.sqrt 2 := s2u_lt 8 (by norm_num1)
        (eq_nn (107233 / 156250) (by norm_num1) (by ring1))
    have haxv : ax = 12 - 8 * Real.sqrt 2 := by
      rw [hax_eq]
      rcases hpq4 with ⟨hp1, hq1⟩ | ⟨hp1, hq1⟩ <;> rw [hp1, hq1] <;> push_cast
      · rw [show (4 + 8 : ℝ) - 8 * Real.sqrt 2 = 12 - 8 * Real.sqrt 2 by ring, abs_of_pos h128]
      · rw [show (-4 + -8 : ℝ) - -8 * Real.sqrt 2 = -(12 - 8 * Real.sqrt 2) by ring,
          abs_neg, abs_of_pos h128]
    have hid : (1 + Real.sqrt 2) * (12 - 8 * Real.sqrt 2) = 4 * Real.sqrt 2 - 4 := by
      ring_nf; rw [sq_sqrt_two]; ring1
    have hab : 217 / 1000 < ay ∧ ay < 402 / 1000 ∨ 1523 / 1000 < ay ∧ ay < 1657 / 1000 := by
      rcases hpair with ⟨h, _⟩ | ⟨h | ⟨h, _⟩, _⟩ | ⟨_, _, h | ⟨h1, h2⟩⟩
      · rw [haxv] at h; exact (not_lt_of_gt (s2u_lt 8 (by norm_num1)
            (eq_nn (195091 / 312500) (by norm_num1) (by ring1))) h).elim
      · change ax < _ at h; rw [haxv] at h
        exact (not_lt_of_gt (s2u_lt 8 (by norm_num1)
            (eq_nn (195091 / 312500) (by norm_num1) (by ring1))) h).elim
      · change _ < ax at h; rw [haxv] at h
        exact (not_lt_of_gt (s2l_lt 9 (by norm_num1)
            (eq_nn (1331843 / 2000000) (by norm_num1) (by ring1))) h).elim
      · exact Or.inl h
      · change ay < (1 + Real.sqrt 2) * ax at h2
        rw [haxv, hid] at h2
        exact Or.inr ⟨h1, lt_trans h2 (s2u_lt 4 (by norm_num1)
            (eq_nn (91 / 625000) (by norm_num1) (by ring1)))⟩
    rw [hay_eq] at hab
    have hv_set : (v = -4 ∨ v = -2 ∨ v = 2 ∨ v = 4) ∧ ¬(u = -4 ∧ v = 2) ∧ ¬(u = 4 ∧ v = -2) := by
      rcases hpq4 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hsmall with h | h <;>
        (have hm := max_le_iff.mp h; have := abs_le.mp hm.1; have := abs_le.mp hm.2; omega)
    have hpar : u % 2 = 0 := by rcases hpq4 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have hint := hab.imp (fun h => uv_band_false u v 217 402 hbound9.2.2.1 h.1 h.2)
      (fun h => uv_band_false u v 1523 1657 hbound9.2.2.1 h.1 h.2)
    have h1 := hu9.1; have h2 := hu9.2
    clear * - h1 h2 hv_set hpar hint
    interval_cases u <;> omega
  have kill_39 : (p = 3 ∧ q = 9) ∨ (p = -3 ∧ q = -9) → False := fun hpq3 => by
    have h912 : (0 : ℝ) < 9 * Real.sqrt 2 - 12 := s2l_lt 9 (by norm_num1)
        (eq_nn (1455843 / 2000000) (by norm_num1) (by ring1))
    have h63 : (0 : ℝ) < 6 - 3 * Real.sqrt 2 := s2u_lt 3 (by norm_num1)
        (eq_nn (2196699 / 1250000) (by norm_num1) (by ring1))
    have haxv : ax = 9 * Real.sqrt 2 - 12 := by
      rw [hax_eq]
      rcases hpq3 with ⟨hp1, hq1⟩ | ⟨hp1, hq1⟩ <;> rw [hp1, hq1] <;> push_cast
      · rw [show (3 + 9 : ℝ) - 9 * Real.sqrt 2 = -(9 * Real.sqrt 2 - 12) by ring,
          abs_neg, abs_of_pos h912]
      · rw [show (-3 + -9 : ℝ) - -9 * Real.sqrt 2 = 9 * Real.sqrt 2 - 12 by ring, abs_of_pos h912]
    have hid : (1 + Real.sqrt 2) * (9 * Real.sqrt 2 - 12) = 6 - 3 * Real.sqrt 2 := by
      ring_nf; rw [sq_sqrt_two]; ring1
    have hab : 217 / 1000 < ay ∧ ay < 402 / 1000 ∨
        1523 / 1000 < ay ∧ ay < 1758 / 1000 ∧ ay < 6 - 3 * Real.sqrt 2 := by
      rcases hpair with ⟨h, _⟩ | ⟨h | ⟨h, _⟩, _⟩ | ⟨_, _, h | ⟨h1, h2⟩⟩
      · rw [haxv] at h; exact (not_lt_of_gt (s2l_lt 9 (by norm_num1)
            (eq_nn (1331843 / 2000000) (by norm_num1) (by ring1))) h).elim
      · change ax < _ at h; rw [haxv] at h
        exact (not_lt_of_gt (s2l_lt 9 (by norm_num1)
            (eq_nn (1331843 / 2000000) (by norm_num1) (by ring1))) h).elim
      · change _ < ax at h; rw [haxv] at h
        exact (not_lt_of_gt (s2u_lt 8 (by norm_num1)
            (eq_nn (195091 / 312500) (by norm_num1) (by ring1))) h).elim
      · exact Or.inl h
      · change ay < (1 + Real.sqrt 2) * ax at h2
        rw [haxv, hid] at h2
        exact Or.inr ⟨h1, lt_trans h2 (s2l_lt 3 (by norm_num1)
            (eq_nn (1281 / 2000000) (by norm_num1) (by ring1))), h2⟩
    have hn33 : ¬(u = -3 ∧ v = 3) ∧ ¬(u = 3 ∧ v = -3) := by
      refine ⟨fun ⟨hu, hv⟩ => ?_, fun ⟨hu, hv⟩ => ?_⟩
      · rw [hay_eq, hu, hv] at hab; push_cast at hab
        rw [show (3 - -3 : ℝ) + -3 * Real.sqrt 2 = 6 - 3 * Real.sqrt 2 by ring,
          abs_of_pos h63] at hab
        rcases hab with ⟨_, h⟩ | ⟨_, _, h⟩
        · exact not_lt_of_gt (s2u_lt 3 (by norm_num1)
              (eq_nn (1694199 / 1250000) (by norm_num1) (by ring1))) h
        · exact lt_irrefl _ h
      · rw [hay_eq, hu, hv] at hab; push_cast at hab
        rw [show (-3 - 3 : ℝ) + 3 * Real.sqrt 2 = -(6 - 3 * Real.sqrt 2) by ring, abs_neg,
          abs_of_pos h63] at hab
        rcases hab with ⟨_, h⟩ | ⟨_, _, h⟩
        · exact not_lt_of_gt (s2u_lt 3 (by norm_num1)
              (eq_nn (1694199 / 1250000) (by norm_num1) (by ring1))) h
        · exact lt_irrefl _ h
    rw [hay_eq] at hab
    have hv_set : v = -3 ∨ v = 3 := by
      rcases hpq3 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hsmall with h | h <;>
        (have := max_le_iff.mp h; have := abs_le.mp this.2; omega)
    have hpar : u % 2 ≠ 0 := by rcases hpq3 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have hint := hab.imp (fun h => uv_band_false u v 217 402 hbound9.2.2.1 h.1 h.2)
      (fun h => uv_band_false u v 1523 1758 hbound9.2.2.1 h.1 h.2.1)
    have h1 := hu9.1; have h2 := hu9.2
    clear * - h1 h2 hn33 hv_set hpar hint
    interval_cases u <;> omega
  rcases hpq with ⟨hp0, hq0⟩ | h14 | hm14 | h48 | hm48 | h39 | hm39
  · have hdi3 : -3 ≤ di ∧ di ≤ 3 := by
      rcases hsmall with h | h <;> (have := abs_le.mp (max_le_iff.mp h).1; omega)
    have hdj3 : -3 ≤ dj ∧ dj ≤ 3 := by
      rcases hsmall with h | h <;> (have := abs_le.mp (max_le_iff.mp h).2; omega)
    have hnz : u ≠ 0 ∨ v ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (Prod.ext (by omega) (by omega))
    have hay_b : (-110 / 1000 < ay ∧ ay < 110 / 1000) ∨ 1196 / 1000 < ay ∧ ay < 1415 / 1000 ∨
        1850 / 1000 < ay ∧ ay < 2000 / 1000 := by
      have hax0 : ax = 0 := by
        rw [hax_eq, hp0, hq0]
        simp only [Int.cast_zero, add_zero, zero_mul, sub_self, abs_zero]
      have hay0 : -110 / 1000 < ay := lt_of_lt_of_le (by norm_num1) hay_nn
      rcases hpair with ⟨_, h | h⟩ | ⟨_, h | h⟩ | ⟨h, _, _⟩
      · exact Or.inl ⟨hay0, lt_trans h (by norm_num1)⟩
      · exact Or.inr (Or.inr ⟨h.1, lt_of_lt_of_eq h.2 (by norm_num1)⟩)
      · exact Or.inl ⟨hay0, h⟩
      · exact Or.inr (Or.inl ⟨h.1, lt_trans h.2 (s2u_lt 1 (by norm_num1)
            (eq_nn (983 / 1250000) (by norm_num1) (by ring1)))⟩)
      · change _ < ax at h; rw [hax0] at h
        exact (not_lt_of_gt (s2l_lt (1 / 2) (by norm_num1)
            (eq_nn (2580427 / 4000000) (by norm_num1) (by ring1))) h).elim
    rw [hay_eq] at hay_b
    have hu6 : -6 ≤ u ∧ u ≤ 6 ∧ u % 2 = 0 ∧ v % 2 = 0 ∧ -6 ≤ v ∧ v ≤ 6 := by omega
    have hnu0 : u ≠ 0 := by
      intro hu0; rw [hu0] at hay_b; push_cast at hay_b
      simp only [sub_zero, zero_mul, add_zero] at hay_b
      have hv2 : (2 : ℝ) ≤ |(v : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast (show (2 : ℤ) ≤ |v| from le_abs.mpr (by omega))
      rcases hay_b with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
        exact not_lt_of_ge hv2 (lt_of_lt_of_le h (by norm_num1))
    have hint := hay_b.imp (fun h => uv_band_false u v (-110) 110 hbound9.2.2.1
      (by push_cast; simpa only [neg_div] using h.1) h.2)
      (fun h => h.imp (fun h1 => uv_band_false u v 1196 1415 hbound9.2.2.1 h1.1 h1.2)
        (fun h2 => uv_band_false u v 1850 2000 hbound9.2.2.1 h2.1 h2.2))
    rcases hu6 with ⟨hu1, hu2, hupar, hvpar, _, _⟩
    clear * - hu9 hv9 hint hnu0 hu1 hu2 hupar hvpar
    interval_cases u <;> omega
  · exact kill_14 (Or.inl h14)
  · exact kill_14 (Or.inr hm14)
  · exact kill_48 (Or.inl h48)
  · exact kill_48 (Or.inr hm48)
  · exact kill_39 (Or.inl h39)
  · exact kill_39 (Or.inr hm39)

private lemma eval_strip_and_bad (i j r k m : ℤ)
    (hr : -1 / 2 ≤ (i : ℝ) * (Real.sqrt 2 - 1) + (j : ℝ) - (r : ℝ) ∧
          (i : ℝ) * (Real.sqrt 2 - 1) + (j : ℝ) - (r : ℝ) < 1 / 2)
    (hk : -1 / 2 ≤ (i : ℝ) - (r : ℝ) / Real.sqrt 2 - (k : ℝ) ∧
          (i : ℝ) - (r : ℝ) / Real.sqrt 2 - (k : ℝ) < 1 / 2)
    (hm : -1 / 2 ≤ (r : ℝ) + (k : ℝ) * (Real.sqrt 2 - 1) - (m : ℝ) ∧
          (r : ℝ) + (k : ℝ) * (Real.sqrt 2 - 1) - (m : ℝ) < 1 / 2) :
    stripBijection (i, j) = (k, m) := by
  have hr' : nearInt ((i : ℝ) * (Real.sqrt 2 - 1) + (j : ℝ)) = r := nearInt_eq_iff.mpr hr
  have hk' : nearInt ((i : ℝ) - (r : ℝ) / Real.sqrt 2) = k := nearInt_eq_iff.mpr hk
  have hm' : nearInt ((r : ℝ) + (k : ℝ) * (Real.sqrt 2 - 1)) = m := nearInt_eq_iff.mpr hm
  simp only [stripBijection, hr', hk', hm']

private lemma isBad_of_strip_eq (i j k m : ℤ) (hP : stripBijection (i, j) = (k, m))
    (hineq : 15 - 10 * Real.sqrt 2 ≤
      (((i - k : ℤ) : ℝ) - ((j + m : ℤ) : ℝ) * (Real.sqrt 2 - 1)) ^ 2 +
      (((i + k : ℤ) : ℝ) * (Real.sqrt 2 - 1) + ((j - m : ℤ) : ℝ)) ^ 2) :
    IsBad (i, j) := by
  unfold IsBad
  rw [hP, le_planeDist_iff (le_of_lt minimaxBound_pos), minimaxBound_sq]
  simp only [symGridG, symGridH, sin_eq_tan_mul_cos]
  have h1 : ((i : ℝ) * Real.cos (Real.pi / 8) -
        (j : ℝ) * ((Real.sqrt 2 - 1) * Real.cos (Real.pi / 8)) -
        ((k : ℝ) * Real.cos (Real.pi / 8) +
          (m : ℝ) * ((Real.sqrt 2 - 1) * Real.cos (Real.pi / 8)))) ^ 2 +
      ((i : ℝ) * ((Real.sqrt 2 - 1) * Real.cos (Real.pi / 8)) +
        (j : ℝ) * Real.cos (Real.pi / 8) -
        (-(k : ℝ) * ((Real.sqrt 2 - 1) * Real.cos (Real.pi / 8)) +
          (m : ℝ) * Real.cos (Real.pi / 8))) ^ 2 =
      Real.cos (Real.pi / 8) ^ 2 *
        ((((i - k : ℤ) : ℝ) - ((j + m : ℤ) : ℝ) * (Real.sqrt 2 - 1)) ^ 2 +
          (((i + k : ℤ) : ℝ) * (Real.sqrt 2 - 1) + ((j - m : ℤ) : ℝ)) ^ 2) := by
    push_cast; ring1
  rw [h1, cos_pi_div_eight_sq]
  have h2 : (2 + Real.sqrt 2) / 4 * (15 - 10 * Real.sqrt 2) = (10 - 5 * Real.sqrt 2) / 4 := by
    linear_combination (-5 / 2) * sq_sqrt_two
  linarith [mul_le_mul_of_nonneg_left hineq (show 0 ≤ (2 + Real.sqrt 2) / 4 by positivity)]

/-- Sharp `L_infty >= 4` separation of all violating pairs of `stripBijection` in both the source
grid and the target grid, together with explicit violating pairs attaining `L_infty` distance `4`
in each grid. -/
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
          |(stripBijection g1).2 - (stripBijection g2).2| = 4) := by
  have div_s2 : ∀ r : ℤ, (r : ℝ) / Real.sqrt 2 = (r : ℝ) * Real.sqrt 2 / 2 := fun r => by
    field_simp [sqrt_two_ne_zero]; rw [sq_sqrt_two]
  refine ⟨fun g1 g2 hne h1 h2 => bad_pair_separation_core h1 h2 hne, ?_, ?_⟩
  · have hP1 : stripBijection (-39, -30) = (-6, -48) :=
      eval_strip_and_bad (-39) (-30) (-46) (-6) (-48)
        (by push_cast; exact ⟨(s2u_lt 39 (by norm_num1)
            (eq_nn (432087 / 1250000) (by norm_num1) (by ring1))).le,
              s2l_lt 39 (by norm_num1) (eq_nn (1308653 / 2000000) (by norm_num1) (by ring1))⟩)
        (by rw [div_s2]; push_cast; exact ⟨(s2l_lt 23 (by norm_num1)
            (eq_nn (53821 / 2000000) (by norm_num1) (by ring1))).le,
              s2u_lt 23 (by norm_num1) (eq_nn (1216359 / 1250000) (by norm_num1) (by ring1))⟩)
        (by push_cast; exact ⟨(s2u_lt 6 (by norm_num1)
            (eq_nn (9199 / 625000) (by norm_num1) (by ring1))).le,
              s2l_lt 6 (by norm_num1) (eq_nn (985281 / 1000000) (by norm_num1) (by ring1))⟩)
    have hP2 : stripBijection (-35, -27) = (-6, -43) :=
      eval_strip_and_bad (-35) (-27) (-41) (-6) (-43)
        (by push_cast; exact ⟨(s2u_lt 35 (by norm_num1)
            (eq_nn (631 / 250000) (by norm_num1) (by ring1))).le,
              s2l_lt 35 (by norm_num1) (eq_nn (398989 / 400000) (by norm_num1) (by ring1))⟩)
        (by rw [div_s2]; push_cast
            exact ⟨(s2l_lt (41 / 2) (by norm_num1)
                (eq_nn (1965507 / 4000000) (by norm_num1) (by ring1))).le,
              s2u_lt (41 / 2) (by norm_num1) (eq_nn (1271553 / 2500000) (by norm_num1) (by ring1))⟩)
        (by push_cast; exact ⟨(s2u_lt 6 (by norm_num1)
            (eq_nn (9199 / 625000) (by norm_num1) (by ring1))).le,
              s2l_lt 6 (by norm_num1) (eq_nn (985281 / 1000000) (by norm_num1) (by ring1))⟩)
    refine ⟨(-39, -30), (-35, -27), by norm_num,
      isBad_of_strip_eq (-39) (-30) (-6) (-48) hP1
        (by have h : (((-39 - -6 : ℤ) : ℝ) - ((-30 + -48 : ℤ) : ℝ) * (Real.sqrt 2 - 1)) ^ 2 +
              (((-39 + -6 : ℤ) : ℝ) * (Real.sqrt 2 - 1) + ((-30 - -48 : ℤ) : ℝ)) ^ 2 =
              32508 - 22986 * Real.sqrt 2 := by push_cast; linear_combination 8109 * sq_sqrt_two
            rw [h]; exact (s2u_lt 22976 (by norm_num1)
                (eq_nn (2213 / 78125) (by norm_num1) (by ring1))).le),
      isBad_of_strip_eq (-35) (-27) (-6) (-43) hP2
        (by have h : (((-35 - -6 : ℤ) : ℝ) - ((-27 + -43 : ℤ) : ℝ) * (Real.sqrt 2 - 1)) ^ 2 +
              (((-35 + -6 : ℤ) : ℝ) * (Real.sqrt 2 - 1) + ((-27 - -43 : ℤ) : ℝ)) ^ 2 =
              26212 - 18534 * Real.sqrt 2 := by push_cast; linear_combination 6581 * sq_sqrt_two
            rw [h]; exact (s2u_lt 18524 (by norm_num1)
                (eq_nn (33523 / 312500) (by norm_num1) (by ring1))).le),
      by norm_num⟩
  · have hP1 : stripBijection (-35, -39) = (2, -52) :=
      eval_strip_and_bad (-35) (-39) (-53) 2 (-52)
        (by push_cast; exact ⟨(s2u_lt 35 (by norm_num1)
            (eq_nn (631 / 250000) (by norm_num1) (by ring1))).le,
              s2l_lt 35 (by norm_num1) (eq_nn (398989 / 400000) (by norm_num1) (by ring1))⟩)
        (by rw [div_s2]; push_cast
            exact ⟨(s2l_lt (53 / 2) (by norm_num1)
                (eq_nn (3906631 / 4000000) (by norm_num1) (by ring1))).le,
              s2u_lt (53 / 2) (by norm_num1) (eq_nn (58349 / 2500000) (by norm_num1) (by ring1))⟩)
        (by push_cast; exact ⟨(s2l_lt 2 (by norm_num1)
            (eq_nn (328427 / 1000000) (by norm_num1) (by ring1))).le,
              s2u_lt 2 (by norm_num1) (eq_nn (419733 / 625000) (by norm_num1) (by ring1))⟩)
    have hP2 : stripBijection (-31, -40) = (6, -51) :=
      eval_strip_and_bad (-31) (-40) (-53) 6 (-51)
        (by push_cast; exact ⟨(s2u_lt 31 (by norm_num1)
            (eq_nn (824223 / 1250000) (by norm_num1) (by ring1))).le,
              s2l_lt 31 (by norm_num1) (eq_nn (681237 / 2000000) (by norm_num1) (by ring1))⟩)
        (by rw [div_s2]; push_cast
            exact ⟨(s2l_lt (53 / 2) (by norm_num1)
                (eq_nn (3906631 / 4000000) (by norm_num1) (by ring1))).le,
              s2u_lt (53 / 2) (by norm_num1) (eq_nn (58349 / 2500000) (by norm_num1) (by ring1))⟩)
        (by push_cast; exact ⟨(s2l_lt 6 (by norm_num1)
            (eq_nn (985281 / 1000000) (by norm_num1) (by ring1))).le,
              s2u_lt 6 (by norm_num1) (eq_nn (9199 / 625000) (by norm_num1) (by ring1))⟩)
    refine ⟨(-35, -39), (-31, -40), by norm_num,
      isBad_of_strip_eq (-35) (-39) 2 (-52) hP1
        (by have h : (((-35 - 2 : ℤ) : ℝ) - ((-39 + -52 : ℤ) : ℝ) * (Real.sqrt 2 - 1)) ^ 2 +
              (((-35 + 2 : ℤ) : ℝ) * (Real.sqrt 2 - 1) + ((-39 - -52 : ℤ) : ℝ)) ^ 2 =
              37240 - 26332 * Real.sqrt 2 := by push_cast; linear_combination 9370 * sq_sqrt_two
            rw [h]; exact (s2u_lt 26322 (by norm_num1)
                (eq_nn (43513 / 625000) (by norm_num1) (by ring1))).le),
      isBad_of_strip_eq (-31) (-40) 6 (-51) hP2
        (by have h : (((-31 - 6 : ℤ) : ℝ) - ((-40 + -51 : ℤ) : ℝ) * (Real.sqrt 2 - 1)) ^ 2 +
              (((-31 + 6 : ℤ) : ℝ) * (Real.sqrt 2 - 1) + ((-40 - -51 : ℤ) : ℝ)) ^ 2 =
              35492 - 25096 * Real.sqrt 2 := by push_cast; linear_combination 8906 * sq_sqrt_two
            rw [h]; exact (s2u_lt 25086 (by norm_num1)
                (eq_nn (23519 / 625000) (by norm_num1) (by ring1))).le),
      by rw [hP1, hP2]; norm_num⟩

/-! ### Section 6. The Four-Pair Locally Repaired Bijection (OEIS A307731) -/

private lemma local_strip_eval (g : ℤ × ℤ) (di dj dk kp mp : ℤ)
    (hdk : -1 / 2 ≤ phaseA g + (di : ℝ) * (Real.sqrt 2 - 1) + (dj : ℝ) - (dk : ℝ) ∧
           phaseA g + (di : ℝ) * (Real.sqrt 2 - 1) + (dj : ℝ) - (dk : ℝ) < 1 / 2)
    (hkp : -1 / 2 ≤ phaseB g + (di : ℝ) - (dk : ℝ) / Real.sqrt 2 - (kp : ℝ) ∧
           phaseB g + (di : ℝ) - (dk : ℝ) / Real.sqrt 2 - (kp : ℝ) < 1 / 2)
    (hmp : -1 / 2 ≤ (dk : ℝ) + (phaseA g - phaseB g * Real.sqrt 2) +
             (kp : ℝ) * (Real.sqrt 2 - 1) - (mp : ℝ) ∧
           (dk : ℝ) + (phaseA g - phaseB g * Real.sqrt 2) +
             (kp : ℝ) * (Real.sqrt 2 - 1) - (mp : ℝ) < 1 / 2) :
    stripBijection (g.1 + di, g.2 + dj) =
      ((stripBijection g).1 + kp,
       stripIdx g + g.1 - g.2 - (stripBijection g).1 + mp) := by
  have hr : nearInt (((g.1 + di : ℤ) : ℝ) * (Real.sqrt 2 - 1) + ((g.2 + dj : ℤ) : ℝ)) =
      stripIdx g + dk := by
    rw [nearInt_eq_iff]
    have : ((g.1 + di : ℤ) : ℝ) * (Real.sqrt 2 - 1) + ((g.2 + dj : ℤ) : ℝ) -
        ((stripIdx g + dk : ℤ) : ℝ) =
        phaseA g + (di : ℝ) * (Real.sqrt 2 - 1) + (dj : ℝ) - (dk : ℝ) := by
      unfold phaseA; push_cast; ring1
    rw [this]; exact hdk
  have hk : nearInt (((g.1 + di : ℤ) : ℝ) - ((stripIdx g + dk : ℤ) : ℝ) / Real.sqrt 2) =
      (stripBijection g).1 + kp := by
    rw [nearInt_eq_iff]
    have : ((g.1 + di : ℤ) : ℝ) - ((stripIdx g + dk : ℤ) : ℝ) / Real.sqrt 2 -
        (((stripBijection g).1 + kp : ℤ) : ℝ) =
        phaseB g + (di : ℝ) - (dk : ℝ) / Real.sqrt 2 - (kp : ℝ) := by
      unfold phaseB; push_cast; ring1
    rw [this]; exact hkp
  have hm : nearInt (((stripIdx g + dk : ℤ) : ℝ) +
      (((stripBijection g).1 + kp : ℤ) : ℝ) * (Real.sqrt 2 - 1)) =
      stripIdx g + g.1 - g.2 - (stripBijection g).1 + mp := by
    rw [nearInt_eq_iff]
    have hd := stripBijection_snd_decomp g
    push_cast at hd
    have : ((stripIdx g + dk : ℤ) : ℝ) +
        (((stripBijection g).1 + kp : ℤ) : ℝ) * (Real.sqrt 2 - 1) -
        ((stripIdx g + g.1 - g.2 - (stripBijection g).1 + mp : ℤ) : ℝ) =
        (dk : ℝ) + (phaseA g - phaseB g * Real.sqrt 2) +
          (kp : ℝ) * (Real.sqrt 2 - 1) - (mp : ℝ) := by
      push_cast; linarith
    rw [this]; exact hmp
  have hstrip : stripBijection (g.1 + di, g.2 + dj) =
      (nearInt (((g.1 + di : ℤ) : ℝ) - ((stripIdx (g.1 + di, g.2 + dj) : ℤ) : ℝ) / Real.sqrt 2),
       nearInt (((stripIdx (g.1 + di, g.2 + dj) : ℤ) : ℝ) +
         ((nearInt (((g.1 + di : ℤ) : ℝ) -
           ((stripIdx (g.1 + di, g.2 + dj) : ℤ) : ℝ) / Real.sqrt 2) : ℤ) : ℝ) *
             (Real.sqrt 2 - 1))) := rfl
  have hr' : stripIdx (g.1 + di, g.2 + dj) = stripIdx g + dk := hr
  rw [hstrip, hr', hk, hm]

private lemma local_dist_lt_minimaxBound (g : ℤ × ℤ) (di dj kp mp : ℤ)
    (hineq : (3 - 2 * Real.sqrt 2) *
        (phaseB g * Real.sqrt 2 + ((di - kp : ℤ) : ℝ) * (Real.sqrt 2 + 1) -
          ((dj + mp : ℤ) : ℝ)) ^ 2 +
      (2 * phaseA g - phaseB g * Real.sqrt 2 + ((di + kp : ℤ) : ℝ) * (Real.sqrt 2 - 1) +
        ((dj - mp : ℤ) : ℝ)) ^ 2 < 15 - 10 * Real.sqrt 2) :
    planeDist (symGridG (g.1 + di, g.2 + dj))
      (symGridH ((stripBijection g).1 + kp,
        stripIdx g + g.1 - g.2 - (stripBijection g).1 + mp)) < minimaxBound := by
  rw [planeDist_lt_iff (le_of_lt minimaxBound_pos), minimaxBound_sq]
  obtain ⟨hd1, hd2⟩ := local_disp_coords g di dj kp mp
  rw [hd1, hd2, mul_pow, mul_pow, sin_pi_div_eight_sq, cos_pi_div_eight_sq]
  set U : ℝ := (phaseB g * Real.sqrt 2 + ((di - kp : ℤ) : ℝ) * (Real.sqrt 2 + 1) -
    ((dj + mp : ℤ) : ℝ)) ^ 2
  set V : ℝ := (2 * phaseA g - phaseB g * Real.sqrt 2 +
    ((di + kp : ℤ) : ℝ) * (Real.sqrt 2 - 1) + ((dj - mp : ℤ) : ℝ)) ^ 2
  have h1 : (2 + Real.sqrt 2) / 4 * ((3 - 2 * Real.sqrt 2) * U + V) =
      (2 - Real.sqrt 2) / 4 * U + (2 + Real.sqrt 2) / 4 * V := by
    linear_combination -((1 : ℝ) / 2) * U * sq_sqrt_two
  have h2 : (2 + Real.sqrt 2) / 4 * (15 - 10 * Real.sqrt 2) = (10 - 5 * Real.sqrt 2) / 4 := by
    linear_combination -((5 : ℝ) / 2) * sq_sqrt_two
  linarith [mul_lt_mul_of_pos_left hineq
    (show (0 : ℝ) < (2 + Real.sqrt 2) / 4 by positivity)]

private lemma repairQuad_isSome_iff (g : ℤ × ℤ) :
    (∃ q, repairQuad g = some q) ↔ IsBad g := by
  unfold repairQuad IsBad
  by_cases h : minimaxBound ≤ planeDist (symGridG g) (symGridH (stripBijection g))
  · rw [if_pos h]
    refine ⟨fun _ => h, fun _ => ?_⟩
    dsimp only
    split_ifs <;> exact ⟨_, rfl⟩
  · rw [if_neg h]
    exact ⟨fun ⟨_, hq⟩ => by simp only [reduceCtorEq] at hq, fun hb => (h hb).elim⟩

private lemma repairQuad_neg (g : ℤ × ℤ) :
    ∀ q, repairQuad g = some q → repairQuad (-g) = some (fun idx => -q idx) := by
  intro q hq
  have hg : IsBad g := (repairQuad_isSome_iff g).mp ⟨q, hq⟩
  have hng : IsBad (-g) := (isBad_neg_iff g).mpr hg
  have hp := phase_neg g
  have hbox := bad_phase_six_boxes (phaseA_mem g) (phaseB_mem g)
    ((isBad_iff_phaseDistSq g).mp hg)
  change (phaseM0 g = 0 ∧ _) ∨ _ at hbox
  have hdef : ∀ x : ℤ × ℤ, IsBad x → repairQuad x =
      if phaseM0 x = 0 then
        if phaseA x < 0 then
          some ![x, (x.1 - 1, x.2), (x.1 - 1, x.2 + 1), (x.1, x.2 + 1)]
        else
          some ![x, (x.1 + 1, x.2), (x.1 + 1, x.2 - 1), (x.1, x.2 - 1)]
      else if phaseM0 x = -1 then
        if phaseA x < 0 then
          some ![x, (x.1 + 1, x.2), (x.1 + 1, x.2 + 1), (x.1, x.2 + 1)]
        else
          some ![x, (x.1, x.2 + 1), (x.1 - 1, x.2 + 1), (x.1 - 1, x.2)]
      else
        if 0 < phaseA x then
          some ![x, (x.1 - 1, x.2), (x.1 - 1, x.2 - 1), (x.1, x.2 - 1)]
        else
          some ![x, (x.1, x.2 - 1), (x.1 + 1, x.2 - 1), (x.1 + 1, x.2)] := by
    intro x hx
    unfold repairQuad IsBad at *
    rw [if_pos hx]; rfl
  rw [hdef g hg] at hq
  rw [hdef (-g) hng, hp.1, hp.2.2]
  have vec_ext : ∀ (f1 f2 : Fin 4 → ℤ × ℤ),
      f1 0 = f2 0 → f1 1 = f2 1 → f1 2 = f2 2 → f1 3 = f2 3 → f1 = f2 := by
    intro f1 f2 h0 h1 h2 h3; funext idx; fin_cases idx <;> assumption
  rcases hbox with ⟨hm, ha, _, _⟩ | ⟨hm, ha, _, _⟩ | ⟨hm, ha, _⟩ | ⟨hm, ha, _⟩ |
      ⟨hm, ha, _, _⟩ | ⟨hm, _, ha, _⟩
  all_goals
    change phaseM0 g = _ at hm
    rw [hm] at hq ⊢
    try rw [if_pos (by omega)] at hq
    try rw [if_neg (by omega)] at hq
    try rw [if_pos (by omega)] at hq
    try rw [if_neg (by omega)] at hq
    try rw [if_pos (by linarith)] at hq
    try rw [if_neg (by linarith)] at hq
    try rw [if_pos (by omega)]
    try rw [if_neg (by omega)]
    try rw [if_pos (by omega)]
    try rw [if_neg (by omega)]
    try rw [if_pos (by linarith)]
    try rw [if_neg (by linarith)]
    injection hq with hq'
    subst hq'
    congr 1
    apply vec_ext <;>
      (ext <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Prod.fst_neg, Prod.snd_neg] <;> omega)

private lemma vec4_inj {a b c d : ℤ × ℤ}
    (h01 : a ≠ b) (h02 : a ≠ c) (h03 : a ≠ d) (h12 : b ≠ c) (h13 : b ≠ d) (h23 : c ≠ d) :
    Function.Injective ![a, b, c, d] := by
  intro ⟨r, hr⟩ ⟨s, hs⟩ hrs
  interval_cases r <;> interval_cases s <;>
    first | rfl | exact False.elim (by first
      | exact h01 hrs | exact h01 hrs.symm | exact h02 hrs | exact h02 hrs.symm
      | exact h03 hrs | exact h03 hrs.symm | exact h12 hrs | exact h12 hrs.symm
      | exact h13 hrs | exact h13 hrs.symm | exact h23 hrs | exact h23 hrs.symm)

private lemma repairQuad_case1 (g : ℤ × ℤ) (hm : phaseM0 g = 0) (ha1 : phaseA g < -21 / 50)
    (hb1 : -3 / 50 < phaseB g) (hb2 : phaseB g < 3 / 50) :
    let q : Fin 4 → ℤ × ℤ := ![g, (g.1 - 1, g.2), (g.1 - 1, g.2 + 1), (g.1, g.2 + 1)]
    Function.Injective q ∧ q 0 = g ∧
      (∀ i : Fin 4, max |(q i).1 - g.1| |(q i).2 - g.2| ≤ 1) ∧
      (∀ i : Fin 4, max |(stripBijection (q i)).1 - (stripBijection g).1|
        |(stripBijection (q i)).2 - (stripBijection g).2| ≤ 1) ∧
      (∀ i : Fin 4, planeDist (symGridG (q i)) (symGridH (stripBijection (q (i + 1)))) <
        minimaxBound) := by
  intro q
  have div_s2 : ∀ r : ℤ, (r : ℝ) / Real.sqrt 2 = (r : ℝ) * Real.sqrt 2 / 2 := fun r => by
    rw [div_eq_iff sqrt_two_ne_zero]; linear_combination -((r : ℝ) / 2) * sq_sqrt_two
  have haM := phaseA_mem g
  have hgaM := phaseGa_mem g
  have hs2l : (14142 : ℝ) / 10000 < Real.sqrt 2 :=
    lin_lt1 sqrt_two_bounds.1 1 one_pos (eq_nn (27 / 2000000) (by norm_num1) (by ring1))
  have hs2u : Real.sqrt 2 < 14143 / 10000 :=
    lin_lt1 sqrt_two_bounds.2 1 one_pos (eq_nn (27 / 312500) (by norm_num1) (by ring1))
  have hsq2 := sq_sqrt_two
  have hc0 : 0 < 3 - 2 * Real.sqrt 2 := lin_lt1 hs2u 2 two_pos
      (eq_nn (857 / 5000) (by norm_num1) (by ring1))
  let hb0 : ℤ := stripIdx g + g.1 - g.2 - (stripBijection g).1
  have hm_base := stripBijection_snd_eq g
  have hg00 : (g.1 + 0, g.2 + 0) = g := by ext <;> omega
  rw [hm, Int.cast_zero, add_zero] at hgaM
  have hP0 : stripBijection g = ((stripBijection g).1 + 0, hb0 + 0) := by
    ext
    · simp only [add_zero]
    · rw [hm_base, hm]
  have hbs1 : -(213 / 2500 : ℝ) < phaseB g * Real.sqrt 2 :=
    lt_trans (show -(213 / 2500 : ℝ) < -(3 / 50 : ℝ) * Real.sqrt 2 from
        lin_lt1 hs2u (3 / 50) (by norm_num1) (eq_nn (171 / 500000) (by norm_num1) (by ring1)))
      (mul_lt_mul_of_pos_right (by simpa only [neg_div] using hb1) sqrt_two_pos)
  have hbs2 : phaseB g * Real.sqrt 2 < 213 / 2500 :=
    lt_trans (mul_lt_mul_of_pos_right hb2 sqrt_two_pos)
      (show (3 / 50 : ℝ) * Real.sqrt 2 < 213 / 2500 from
        lin_lt1 hs2u (3 / 50) (by norm_num1) (eq_nn (171 / 500000) (by norm_num1) (by ring1)))
  have hadk : -1 / 2 ≤ phaseA g + -1 * (Real.sqrt 2 - 1) + 0 - -1 ∧
      phaseA g + -1 * (Real.sqrt 2 - 1) + 0 - -1 < 1 / 2 :=
    ⟨lin_le2 haM.1.le hs2u.le 1 1 zero_le_one zero_le_one
        (eq_nn (5857 / 10000) (by norm_num1) (by ring1)),
     lin_lt2 ha1 hs2l.le 1 1 one_pos zero_le_one (eq_nn (1671 / 5000) (by norm_num1) (by ring1))⟩
  have hgmp : -1 / 2 ≤ (phaseA g - phaseB g * Real.sqrt 2) - (Real.sqrt 2 - 1) + 1 ∧
      (phaseA g - phaseB g * Real.sqrt 2) - (Real.sqrt 2 - 1) + 1 < 1 / 2 :=
    ⟨lin_le2 hgaM.2.le hs2u.le 1 1 zero_le_one zero_le_one
        (eq_nn (5857 / 10000) (by norm_num1) (by ring1)),
     lin_lt3 ha1 hbs1.le hs2l.le 1 1 1 one_pos zero_le_one zero_le_one
         (eq_nn (249 / 1000) (by norm_num1) (by ring1))⟩
  have hP1 : stripBijection (g.1 + (-1), g.2 + 0) =
      ((stripBijection g).1 + 0, hb0 + (-1)) :=
    local_strip_eval g (-1) 0 (-1) 0 (-1)
      (by push_cast; exact hadk)
      (by rw [div_s2]; push_cast
          exact ⟨lin_le2 hb1.le hs2l.le 1 (1 / 2) zero_le_one (by norm_num1)
              (eq_nn (1471 / 10000) (by norm_num1) (by ring1)),
            lin_lt2 hb2 hs2u.le 1 (1 / 2) one_pos (by norm_num1)
                (eq_nn (14657 / 20000) (by norm_num1) (by ring1))⟩)
      (by push_cast
          exact ⟨lin_le1 hgaM.2.le 1 zero_le_one (le_of_eq (by ring1)),
            lin_lt1 hgaM.1 1 one_pos (le_of_eq (by ring1))⟩)
  have hP2 : stripBijection (g.1 + (-1), g.2 + 1) =
      ((stripBijection g).1 + (-1), hb0 + (-1)) :=
    local_strip_eval g (-1) 1 0 (-1) (-1)
      (by push_cast; exact ⟨lin_le1 hadk.1 1 zero_le_one (le_of_eq (by ring1)),
            lin_lt1 hadk.2 1 one_pos (le_of_eq (by ring1))⟩)
      (by rw [div_s2]; push_cast
          exact ⟨lin_le1 hb1.le 1 zero_le_one (eq_nn (11 / 25) (by norm_num1) (by ring1)),
            lin_lt1 hb2 1 one_pos (eq_nn (11 / 25) (by norm_num1) (by ring1))⟩)
      (by push_cast; exact ⟨lin_le1 hgmp.1 1 zero_le_one (le_of_eq (by ring1)),
            lin_lt1 hgmp.2 1 one_pos (le_of_eq (by ring1))⟩)
  have hP3 : stripBijection (g.1 + 0, g.2 + 1) =
      ((stripBijection g).1 + (-1), hb0 + 0) :=
    local_strip_eval g 0 1 1 (-1) 0
      (by push_cast
          exact ⟨lin_le1 haM.1.le 1 zero_le_one (le_of_eq (by ring1)),
            lin_lt1 haM.2 1 one_pos (le_of_eq (by ring1))⟩)
      (by rw [div_s2]; push_cast
          exact ⟨lin_le2 hb1.le hs2u.le 1 (1 / 2) zero_le_one (by norm_num1)
              (eq_nn (14657 / 20000) (by norm_num1) (by ring1)),
            lin_lt2 hb2 hs2l.le 1 (1 / 2) one_pos (by norm_num1)
                (eq_nn (1471 / 10000) (by norm_num1) (by ring1))⟩)
      (by push_cast; exact ⟨lin_le1 hgmp.1 1 zero_le_one (le_of_eq (by ring1)),
            lin_lt1 hgmp.2 1 one_pos (le_of_eq (by ring1))⟩)
  have hsub1 : (g.1 - 1, g.2) = (g.1 + (-1), g.2 + 0) := by ext <;> omega
  have hsub2 : (g.1 - 1, g.2 + 1) = (g.1 + (-1), g.2 + 1) := by ext <;> omega
  have hsub3 : (g.1, g.2 + 1) = (g.1 + 0, g.2 + 1) := by ext <;> omega
  have hchk : ∀ a b : ℤ, (-1 ≤ a - b ∧ a - b ≤ 1) → |a - b| ≤ 1 :=
    fun _ _ h => abs_le.mpr h
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · exact vec4_inj (fun h => by cases g; injection h; omega)
      (fun h => by cases g; injection h; omega)
      (fun h => by cases g; injection h; omega)
      (fun h => by cases g; injection h; omega)
      (fun h => by cases g; injection h; omega)
      (fun h => by cases g; injection h; omega)
  · intro r
    fin_cases r <;>
      (dsimp only [q, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val];
       exact max_le (hchk _ _ ⟨by omega, by omega⟩) (hchk _ _ ⟨by omega, by omega⟩))
  · intro ⟨r, hr⟩
    interval_cases r
    · change max |(stripBijection g).1 - (stripBijection g).1|
        |(stripBijection g).2 - (stripBijection g).2| ≤ 1
      exact max_le (hchk _ _ ⟨by omega, by omega⟩) (hchk _ _ ⟨by omega, by omega⟩)
    · change max |(stripBijection (g.1 - 1, g.2)).1 - _|
        |(stripBijection (g.1 - 1, g.2)).2 - _| ≤ 1
      rw [hsub1, hP1, hm_base, hm]; dsimp only [hb0]
      exact max_le (hchk _ _ ⟨by omega, by omega⟩) (hchk _ _ ⟨by omega, by omega⟩)
    · change max |(stripBijection (g.1 - 1, g.2 + 1)).1 - _|
        |(stripBijection (g.1 - 1, g.2 + 1)).2 - _| ≤ 1
      rw [hsub2, hP2, hm_base, hm]; dsimp only [hb0]
      exact max_le (hchk _ _ ⟨by omega, by omega⟩) (hchk _ _ ⟨by omega, by omega⟩)
    · change max |(stripBijection (g.1, g.2 + 1)).1 - _|
        |(stripBijection (g.1, g.2 + 1)).2 - _| ≤ 1
      rw [hsub3, hP3, hm_base, hm]; dsimp only [hb0]
      exact max_le (hchk _ _ ⟨by omega, by omega⟩) (hchk _ _ ⟨by omega, by omega⟩)
  · have hid1 : (3 - 2 * Real.sqrt 2) * 1 ^ 2 + (2 * Real.sqrt 2 - 2) ^ 2 =
        15 - 10 * Real.sqrt 2 := by linear_combination (4 : ℝ) * hsq2
    have h11_3 : (3 - 2 * Real.sqrt 2) * (11 / 10) ^ 2 + (3 / 10) ^ 2 < 15 - 10 * Real.sqrt 2 :=
      lin_lt1 hs2u (379 / 50) (by norm_num1) (eq_nn (279803 / 500000) (by norm_num1) (by ring1))
    have h48 : (0 : ℝ) < 8 - 4 * Real.sqrt 2 := lin_lt1 hs2u 4 (by norm_num1)
        (eq_nn (5857 / 2500) (by norm_num1) (by ring1))
    have hvb : (2 * phaseA g - phaseB g * Real.sqrt 2 + 0 * (Real.sqrt 2 - 1) + 1) ^ 2 <
        (3 / 10) ^ 2 :=
      sq_lt_of_bounds
        (lin_lt2 haM.1 hgaM.2.le 1 1 one_pos zero_le_one (eq_nn (3 / 10) (by norm_num1) (by ring1)))
        (lin_lt2 ha1 hbs1.le 2 1 two_pos zero_le_one (eq_nn (137 / 2500) (by norm_num1) (by ring1)))
    intro r
    fin_cases r
    · change planeDist (symGridG g) (symGridH (stripBijection (g.1 - 1, g.2))) < minimaxBound
      rw [hsub1, hP1]; conv_lhs => arg 1; arg 1; rw [← hg00]
      apply local_dist_lt_minimaxBound; push_cast
      have hu : (phaseB g * Real.sqrt 2 + 0 * (Real.sqrt 2 + 1) - (-1)) ^ 2 < (11 / 10) ^ 2 :=
        sq_lt_of_bounds (lin_lt1 hbs1 1 one_pos (eq_nn (5037 / 2500) (by norm_num1) (by ring1)))
          (lin_lt1 hbs2 1 one_pos (eq_nn (37 / 2500) (by norm_num1) (by ring1)))
      exact lt_trans (add_lt_add (mul_lt_mul_of_pos_left hu hc0) hvb) h11_3
    · change planeDist (symGridG (g.1 - 1, g.2))
          (symGridH (stripBijection (g.1 - 1, g.2 + 1))) < minimaxBound
      rw [hsub1, hsub2, hP2]
      apply local_dist_lt_minimaxBound; push_cast
      rcases le_or_gt (phaseB g) 0 with hbn | hbp
      · have hbs0 := mul_nonpos_of_nonpos_of_nonneg hbn (le_of_lt sqrt_two_pos)
        have hu : (phaseB g * Real.sqrt 2 + 0 * (Real.sqrt 2 + 1) - (-1)) ^ 2 ≤ 1 ^ 2 :=
          sq_le_of_bounds (lin_le1 hbs1.le 1 zero_le_one
              (eq_nn (4787 / 2500) (by norm_num1) (by ring1)))
            (lin_le1 hbs0 1 zero_le_one (le_of_eq (by ring1)))
        have hv : (2 * phaseA g - phaseB g * Real.sqrt 2 + -2 * (Real.sqrt 2 - 1) + 1) ^ 2 <
            (2 * Real.sqrt 2 - 2) ^ 2 :=
          sq_lt_of_bounds
            (lin_lt2 haM.1 hbs0 2 1 two_pos zero_le_one (le_of_eq (by ring1)))
            (lin_lt3 ha1 hbs1.le hs2l.le 2 1 4 two_pos zero_le_one (by norm_num1)
              (eq_nn (3529 / 2500) (by norm_num1) (by ring1)))
        exact lt_of_lt_of_eq (add_lt_add_of_le_of_lt
          (mul_le_mul_of_nonneg_left hu (le_of_lt hc0)) hv) hid1
      · have hv : (2 * phaseA g - phaseB g * Real.sqrt 2 + -2 * (Real.sqrt 2 - 1) + 1) ^ 2 <
            (2 * Real.sqrt 2 - 2 - phaseB g * Real.sqrt 2) ^ 2 :=
          sq_lt_of_bounds
            (lin_lt1 hgaM.2 2 two_pos (le_of_eq (by ring1)))
            (lin_lt2 ha1 hs2l.le 2 4 two_pos (by norm_num1)
                (eq_nn (1871 / 1250) (by norm_num1) (by ring1)))
        have hpoly : (3 - 2 * Real.sqrt 2) *
              (phaseB g * Real.sqrt 2 + 0 * (Real.sqrt 2 + 1) - (-1)) ^ 2 +
            (2 * Real.sqrt 2 - 2 - phaseB g * Real.sqrt 2) ^ 2 - (15 - 10 * Real.sqrt 2) =
            phaseB g * ((8 - 4 * Real.sqrt 2) * phaseB g - (16 - 10 * Real.sqrt 2)) := by
          linear_combination ((4 - 2 * Real.sqrt 2) * phaseB g ^ 2 - 8 * phaseB g + 4) * hsq2
        have hneg : (8 - 4 * Real.sqrt 2) * phaseB g - (16 - 10 * Real.sqrt 2) < 0 :=
          lin_lt2 (mul_lt_mul_of_pos_left hb2 h48) hs2u.le 1 (244 / 25) one_pos (by norm_num1)
            (eq_nn (107277 / 62500) (by norm_num1) (by ring1))
        exact lt_trans (add_lt_add_of_le_of_lt le_rfl hv)
          (sub_neg.mp (by rw [hpoly]; exact mul_neg_of_pos_of_neg hbp hneg))
    · change planeDist (symGridG (g.1 - 1, g.2 + 1))
          (symGridH (stripBijection (g.1, g.2 + 1))) < minimaxBound
      rw [hsub2, hsub3, hP3]
      apply local_dist_lt_minimaxBound; push_cast
      rcases le_or_gt 0 (phaseB g) with hbp | hbn
      · have hbs0 := mul_nonneg hbp (le_of_lt sqrt_two_pos)
        have hu : (phaseB g * Real.sqrt 2 + 0 * (Real.sqrt 2 + 1) - 1) ^ 2 ≤ 1 ^ 2 :=
          sq_le_of_bounds (lin_le1 hbs0 1 zero_le_one (le_of_eq (by ring1)))
            (lin_le1 hbs2.le 1 zero_le_one (eq_nn (4787 / 2500) (by norm_num1) (by ring1)))
        have hv : (2 * phaseA g - phaseB g * Real.sqrt 2 + -2 * (Real.sqrt 2 - 1) + 1) ^ 2 <
            (2 * Real.sqrt 2 - 2) ^ 2 :=
          sq_lt_of_bounds
            (lin_lt2 hgaM.2 haM.1.le 1 1 one_pos zero_le_one (le_of_eq (by ring1)))
            (lin_lt3 ha1 hbs0 hs2l.le 2 1 4 two_pos zero_le_one (by norm_num1)
              (eq_nn (1871 / 1250) (by norm_num1) (by ring1)))
        exact lt_of_lt_of_eq (add_lt_add_of_le_of_lt
          (mul_le_mul_of_nonneg_left hu (le_of_lt hc0)) hv) hid1
      · have hv : (2 * phaseA g - phaseB g * Real.sqrt 2 + -2 * (Real.sqrt 2 - 1) + 1) ^ 2 <
            (2 * Real.sqrt 2 - 2 + phaseB g * Real.sqrt 2) ^ 2 :=
          sq_lt_of_bounds
            (lin_lt1 haM.1 2 two_pos (le_of_eq (by ring1)))
            (lin_lt3 ha1 hbs1.le hs2l.le 2 2 4 two_pos zero_le_two (by norm_num1)
              (eq_nn (829 / 625) (by norm_num1) (by ring1)))
        have hpoly : (3 - 2 * Real.sqrt 2) *
              (phaseB g * Real.sqrt 2 + 0 * (Real.sqrt 2 + 1) - 1) ^ 2 +
            (2 * Real.sqrt 2 - 2 + phaseB g * Real.sqrt 2) ^ 2 - (15 - 10 * Real.sqrt 2) =
            (-phaseB g) * ((8 - 4 * Real.sqrt 2) * (-phaseB g) - (16 - 10 * Real.sqrt 2)) := by
          linear_combination ((4 - 2 * Real.sqrt 2) * phaseB g ^ 2 + 8 * phaseB g + 4) * hsq2
        have hnb : -phaseB g < 3 / 50 := lin_lt1 hb1 1 one_pos (le_of_eq (by ring1))
        have hneg : (8 - 4 * Real.sqrt 2) * (-phaseB g) - (16 - 10 * Real.sqrt 2) < 0 :=
          lin_lt2 (mul_lt_mul_of_pos_left hnb h48) hs2u.le 1 (244 / 25) one_pos (by norm_num1)
            (eq_nn (107277 / 62500) (by norm_num1) (by ring1))
        exact lt_trans (add_lt_add_of_le_of_lt le_rfl hv)
          (sub_neg.mp (by rw [hpoly]; exact mul_neg_of_pos_of_neg (neg_pos.mpr hbn) hneg))
    · change planeDist (symGridG (g.1, g.2 + 1)) (symGridH (stripBijection g)) < minimaxBound
      rw [hsub3, hP0]
      apply local_dist_lt_minimaxBound; push_cast
      have hu : (phaseB g * Real.sqrt 2 + 0 * (Real.sqrt 2 + 1) - 1) ^ 2 < (11 / 10) ^ 2 :=
        sq_lt_of_bounds (lin_lt1 hbs1 1 one_pos (eq_nn (37 / 2500) (by norm_num1) (by ring1)))
          (lin_lt1 hbs2 1 one_pos (eq_nn (5037 / 2500) (by norm_num1) (by ring1)))
      exact lt_trans (add_lt_add (mul_lt_mul_of_pos_left hu hc0) hvb) h11_3

private lemma repairQuad_case3 (g : ℤ × ℤ) (hm : phaseM0 g = -1) (ha1 : phaseA g < -11 / 25)
    (hb1 : 11 / 25 < phaseB g) :
    let q : Fin 4 → ℤ × ℤ := ![g, (g.1 + 1, g.2), (g.1 + 1, g.2 + 1), (g.1, g.2 + 1)]
    Function.Injective q ∧ q 0 = g ∧
      (∀ i : Fin 4, max |(q i).1 - g.1| |(q i).2 - g.2| ≤ 1) ∧
      (∀ i : Fin 4, max |(stripBijection (q i)).1 - (stripBijection g).1|
        |(stripBijection (q i)).2 - (stripBijection g).2| ≤ 1) ∧
      (∀ i : Fin 4, planeDist (symGridG (q i)) (symGridH (stripBijection (q (i + 1)))) <
        minimaxBound) := by
  intro q
  have div_s2 : ∀ r : ℤ, (r : ℝ) / Real.sqrt 2 = (r : ℝ) * Real.sqrt 2 / 2 := fun r => by
    rw [div_eq_iff sqrt_two_ne_zero]; linear_combination -((r : ℝ) / 2) * sq_sqrt_two
  have haM := phaseA_mem g
  have hbM := phaseB_mem g
  have hgaM := phaseGa_mem g
  have hs2l : (14142 : ℝ) / 10000 < Real.sqrt 2 :=
    lin_lt1 sqrt_two_bounds.1 1 one_pos (eq_nn (27 / 2000000) (by norm_num1) (by ring1))
  have hs2u : Real.sqrt 2 < 14143 / 10000 :=
    lin_lt1 sqrt_two_bounds.2 1 one_pos (eq_nn (27 / 312500) (by norm_num1) (by ring1))
  have hc0 : 0 < 3 - 2 * Real.sqrt 2 := lin_lt1 hs2u 2 two_pos
      (eq_nn (857 / 5000) (by norm_num1) (by ring1))
  let hb0 : ℤ := stripIdx g + g.1 - g.2 - (stripBijection g).1
  have hm_base := stripBijection_snd_eq g
  have hg00 : (g.1 + 0, g.2 + 0) = g := by ext <;> omega
  rw [hm, Int.cast_neg, Int.cast_one] at hgaM
  have hbs_l : (311 / 500 : ℝ) < phaseB g * Real.sqrt 2 :=
    lt_trans (show (311 / 500 : ℝ) < (11 / 25 : ℝ) * Real.sqrt 2 from
        lin_lt1 hs2l (11 / 25) (by norm_num1) (eq_nn (31 / 125000) (by norm_num1) (by ring1)))
      (mul_lt_mul_of_pos_right hb1 sqrt_two_pos)
  have hbs_u : phaseB g * Real.sqrt 2 < Real.sqrt 2 / 2 :=
    lin_lt1 (mul_lt_mul_of_pos_right hbM.2 sqrt_two_pos) 1 one_pos (le_of_eq (by ring1))
  have hbs_ur : phaseB g * Real.sqrt 2 < 7072 / 10000 :=
    lin_lt2 hbs_u hs2u.le 1 (1 / 2) one_pos (by norm_num1)
        (eq_nn (1 / 20000) (by norm_num1) (by ring1))
  have hchk : ∀ a b : ℤ, (-1 ≤ a - b ∧ a - b ≤ 1) → |a - b| ≤ 1 :=
    fun _ _ h => abs_le.mpr h
  have hadk : -1 / 2 ≤ phaseA g + (Real.sqrt 2 - 1) ∧ phaseA g + (Real.sqrt 2 - 1) < 1 / 2 :=
    ⟨lin_le2 haM.1.le hs2l.le 1 1 zero_le_one zero_le_one
        (eq_nn (2071 / 5000) (by norm_num1) (by ring1)),
     lin_lt2 ha1 hs2u.le 1 1 one_pos zero_le_one (eq_nn (5257 / 10000) (by norm_num1) (by ring1))⟩
  have hbkp : -1 / 2 ≤ phaseB g - Real.sqrt 2 / 2 ∧ phaseB g - Real.sqrt 2 / 2 < 1 / 2 :=
    ⟨lin_le2 hb1.le hs2u.le 1 (1 / 2) zero_le_one (by norm_num1)
        (eq_nn (4657 / 20000) (by norm_num1) (by ring1)),
     lin_lt2 hbM.2 hs2l.le 1 (1 / 2) one_pos (by norm_num1)
         (eq_nn (7071 / 10000) (by norm_num1) (by ring1))⟩
  have hgmp : -1 / 2 ≤ phaseA g - phaseB g * Real.sqrt 2 + Real.sqrt 2 ∧
      phaseA g - phaseB g * Real.sqrt 2 + Real.sqrt 2 < 1 / 2 :=
    ⟨le_of_lt (lin_lt3 haM.1 hbs_u.le hs2l.le 1 1 (1 / 2) one_pos zero_le_one (by norm_num1)
        (eq_nn (7071 / 10000) (by norm_num1) (by ring1))),
     lin_lt3 ha1 hbs_l.le hs2u.le 1 1 1 one_pos zero_le_one zero_le_one
         (eq_nn (1477 / 10000) (by norm_num1) (by ring1))⟩
  have hP0 : stripBijection g = ((stripBijection g).1 + 0, hb0 + (-1)) := by
    ext
    · simp only [add_zero]
    · rw [hm_base, hm]
  have hP1 : stripBijection (g.1 + 1, g.2 + 0) = ((stripBijection g).1 + 1, hb0 + (-1)) :=
    local_strip_eval g 1 0 0 1 (-1)
      (by push_cast; exact ⟨lin_le1 hadk.1 1 zero_le_one (le_of_eq (by ring1)),
            lin_lt1 hadk.2 1 one_pos (le_of_eq (by ring1))⟩)
      (by rw [div_s2]; push_cast
          exact ⟨lin_le1 hb1.le 1 zero_le_one (eq_nn (47 / 50) (by norm_num1) (by ring1)),
            lin_lt1 hbM.2 1 one_pos (le_of_eq (by ring1))⟩)
      (by push_cast; exact ⟨lin_le1 hgmp.1 1 zero_le_one (le_of_eq (by ring1)),
            lin_lt1 hgmp.2 1 one_pos (le_of_eq (by ring1))⟩)
  have hP2 : stripBijection (g.1 + 1, g.2 + 1) = ((stripBijection g).1 + 1, hb0 + 0) :=
    local_strip_eval g 1 1 1 1 0
      (by push_cast; exact ⟨lin_le1 hadk.1 1 zero_le_one (le_of_eq (by ring1)),
            lin_lt1 hadk.2 1 one_pos (le_of_eq (by ring1))⟩)
      (by rw [div_s2]; push_cast; exact ⟨lin_le1 hbkp.1 1 zero_le_one (le_of_eq (by ring1)),
            lin_lt1 hbkp.2 1 one_pos (le_of_eq (by ring1))⟩)
      (by push_cast; exact ⟨lin_le1 hgmp.1 1 zero_le_one (le_of_eq (by ring1)),
            lin_lt1 hgmp.2 1 one_pos (le_of_eq (by ring1))⟩)
  have hP3 : stripBijection (g.1 + 0, g.2 + 1) = ((stripBijection g).1 + 0, hb0 + 0) :=
    local_strip_eval g 0 1 1 0 0
      (by push_cast
          exact ⟨lin_le1 haM.1.le 1 zero_le_one (le_of_eq (by ring1)),
            lin_lt1 haM.2 1 one_pos (le_of_eq (by ring1))⟩)
      (by rw [div_s2]; push_cast; exact ⟨lin_le1 hbkp.1 1 zero_le_one (le_of_eq (by ring1)),
            lin_lt1 hbkp.2 1 one_pos (le_of_eq (by ring1))⟩)
      (by push_cast
          exact ⟨lin_le1 hgaM.2.le 1 zero_le_one (le_of_eq (by ring1)),
            lin_lt1 hgaM.1 1 one_pos (le_of_eq (by ring1))⟩)
  have hsub1 : (g.1 + 1, g.2) = (g.1 + 1, g.2 + 0) := by ext <;> omega
  have hsub3 : (g.1, g.2 + 1) = (g.1 + 0, g.2 + 1) := by ext <;> omega
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · exact vec4_inj (fun h => by cases g; injection h; omega)
      (fun h => by cases g; injection h; omega)
      (fun h => by cases g; injection h; omega)
      (fun h => by cases g; injection h; omega)
      (fun h => by cases g; injection h; omega)
      (fun h => by cases g; injection h; omega)
  · intro r
    fin_cases r <;>
      (dsimp only [q, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val];
       exact max_le (hchk _ _ ⟨by omega, by omega⟩) (hchk _ _ ⟨by omega, by omega⟩))
  · intro ⟨r, hr⟩
    interval_cases r
    · change max |(stripBijection g).1 - (stripBijection g).1|
        |(stripBijection g).2 - (stripBijection g).2| ≤ 1
      exact max_le (hchk _ _ ⟨by omega, by omega⟩) (hchk _ _ ⟨by omega, by omega⟩)
    · change max |(stripBijection (g.1 + 1, g.2)).1 - _|
        |(stripBijection (g.1 + 1, g.2)).2 - _| ≤ 1
      rw [hsub1, hP1, hm_base, hm]; dsimp only [hb0]
      exact max_le (hchk _ _ ⟨by omega, by omega⟩) (hchk _ _ ⟨by omega, by omega⟩)
    · change max |(stripBijection (g.1 + 1, g.2 + 1)).1 - _|
        |(stripBijection (g.1 + 1, g.2 + 1)).2 - _| ≤ 1
      rw [hP2, hm_base, hm]; dsimp only [hb0]
      exact max_le (hchk _ _ ⟨by omega, by omega⟩) (hchk _ _ ⟨by omega, by omega⟩)
    · change max |(stripBijection (g.1, g.2 + 1)).1 - _|
        |(stripBijection (g.1, g.2 + 1)).2 - _| ≤ 1
      rw [hsub3, hP3, hm_base, hm]; dsimp only [hb0]
      exact max_le (hchk _ _ ⟨by omega, by omega⟩) (hchk _ _ ⟨by omega, by omega⟩)
  · set δb : ℝ := 1 / 2 - phaseB g
    have hδb : 0 < δb ∧ δb < 3 / 50 :=
      ⟨sub_pos.mpr hbM.2, lin_lt1 hb1 1 one_pos (le_of_eq (by unfold δb; ring1))⟩
    have hbs_eq : phaseB g * Real.sqrt 2 = Real.sqrt 2 / 2 - δb * Real.sqrt 2 := by
      unfold δb; ring1
    have hδs1 : 0 < δb * Real.sqrt 2 := mul_pos hδb.1 sqrt_two_pos
    have hδs2 : δb * Real.sqrt 2 < 213 / 2500 :=
      lt_trans (mul_lt_mul_of_pos_right hδb.2 sqrt_two_pos)
        (show (3 / 50 : ℝ) * Real.sqrt 2 < 213 / 2500 from
          lin_lt1 hs2u (3 / 50) (by norm_num1) (eq_nn (171 / 500000) (by norm_num1) (by ring1)))
    have h48 : (0 : ℝ) < 8 - 4 * Real.sqrt 2 := lin_lt1 hs2u 4 (by norm_num1)
        (eq_nn (5857 / 2500) (by norm_num1) (by ring1))
    intro r
    fin_cases r
    · change planeDist (symGridG g) (symGridH (stripBijection (g.1 + 1, g.2))) < minimaxBound
      rw [hsub1, hP1]; conv_lhs => arg 1; arg 1; rw [← hg00]
      apply local_dist_lt_minimaxBound; push_cast
      have hu : (phaseB g * Real.sqrt 2 + -1 * (Real.sqrt 2 + 1) - -1) ^ 2 <
          (4 / 5) ^ 2 :=
        sq_lt_of_bounds (lin_lt2 hbs_l hs2u.le 1 1 one_pos zero_le_one
            (eq_nn (77 / 10000) (by norm_num1) (by ring1)))
          (lin_lt2 hbs_u hs2l.le 1 (1 / 2) one_pos (by norm_num1)
              (eq_nn (15071 / 10000) (by norm_num1) (by ring1)))
      have hv : (2 * phaseA g - phaseB g * Real.sqrt 2 + 1 * (Real.sqrt 2 - 1) +
          1) ^ 2 < (7 / 10) ^ 2 :=
        sq_lt_of_bounds
          (lin_lt3 haM.1 hbs_u.le hs2l.le 2 1 (1 / 2) two_pos zero_le_one (by norm_num1)
            (eq_nn (4071 / 10000) (by norm_num1) (by ring1)))
          (lin_lt3 ha1 hbs_l.le hs2u.le 2 1 1 two_pos zero_le_one zero_le_one
            (eq_nn (7877 / 10000) (by norm_num1) (by ring1)))
      exact lt_trans (add_lt_add (mul_lt_mul_of_pos_left hu hc0) hv)
        (show (3 - 2 * Real.sqrt 2) * (4 / 5) ^ 2 + (7 / 10) ^ 2 < 15 - 10 * Real.sqrt 2 from
          lin_lt1 hs2u (218 / 25) (by norm_num1) (eq_nn (32163 / 125000) (by norm_num1) (by ring1)))
    · change planeDist (symGridG (g.1 + 1, g.2))
          (symGridH (stripBijection (g.1 + 1, g.2 + 1))) < minimaxBound
      rw [hsub1, hP2]
      apply local_dist_lt_minimaxBound; push_cast
      have hu : (phaseB g * Real.sqrt 2 + 0 * (Real.sqrt 2 + 1) - 0) ^ 2 =
          (Real.sqrt 2 / 2 - δb * Real.sqrt 2) ^ 2 := by rw [hbs_eq]; ring1
      have hv : (2 * phaseA g - phaseB g * Real.sqrt 2 + 2 * (Real.sqrt 2 - 1) +
          0) ^ 2 < (3 - 3 * Real.sqrt 2 / 2 - δb * Real.sqrt 2) ^ 2 :=
        sq_lt_of_bounds
          (by rw [hbs_eq]; exact lin_lt1 haM.1 2 two_pos (le_of_eq (by ring1)))
          (by rw [hbs_eq]
              exact lin_lt3 ha1 hδs2.le hs2u.le 2 2 3 two_pos zero_le_two (by norm_num1)
                (eq_nn (14667 / 10000) (by norm_num1) (by ring1)))
      have hpoly : (3 - 2 * Real.sqrt 2) * (Real.sqrt 2 / 2 - δb * Real.sqrt 2) ^ 2 +
          (3 - 3 * Real.sqrt 2 / 2 - δb * Real.sqrt 2) ^ 2 - (15 - 10 * Real.sqrt 2) =
          δb * ((8 - 4 * Real.sqrt 2) * δb - 2 * Real.sqrt 2) := by
        ring_nf; simp only [sqrt_two_pows.1, sqrt_two_pows.2.1]; ring1
      have hneg : (8 - 4 * Real.sqrt 2) * δb - 2 * Real.sqrt 2 < 0 :=
        lin_lt2 (mul_lt_mul_of_pos_left hδb.2 h48) hs2l.le 1 (56 / 25) one_pos (by norm_num1)
          (eq_nn (41997 / 15625) (by norm_num1) (by ring1))
      exact lt_trans (add_lt_add_of_le_of_lt (congrArg ((3 - 2 * Real.sqrt 2) * ·) hu).le hv)
        (sub_neg.mp (by rw [hpoly]; exact mul_neg_of_pos_of_neg hδb.1 hneg))
    · change planeDist (symGridG (g.1 + 1, g.2 + 1))
          (symGridH (stripBijection (g.1, g.2 + 1))) < minimaxBound
      rw [hsub3, hP3]
      apply local_dist_lt_minimaxBound; push_cast
      have hpoly : (3 - 2 * Real.sqrt 2) * (3 * Real.sqrt 2 / 2 - δb * Real.sqrt 2) ^ 2 +
          (1 - Real.sqrt 2 / 2 - δb * Real.sqrt 2) ^ 2 - (15 - 10 * Real.sqrt 2) =
          δb * ((8 - 4 * Real.sqrt 2) * δb - (16 - 10 * Real.sqrt 2)) := by
        ring_nf; simp only [sqrt_two_pows.1, sqrt_two_pows.2.1]; ring1
      have hu2 : (phaseB g * Real.sqrt 2 + 1 * (Real.sqrt 2 + 1) - 1) ^ 2 =
          (3 * Real.sqrt 2 / 2 - δb * Real.sqrt 2) ^ 2 := by rw [hbs_eq]; ring1
      have hv2 : (2 * phaseA g - phaseB g * Real.sqrt 2 + 1 * (Real.sqrt 2 - 1) +
          1) ^ 2 < (1 - Real.sqrt 2 / 2 - δb * Real.sqrt 2) ^ 2 :=
        sq_lt_of_bounds
          (by rw [hbs_eq]; exact lin_lt1 haM.1 2 two_pos (le_of_eq (by ring1)))
          (by rw [hbs_eq]
              exact lin_lt3 ha1 hδs2.le hs2u.le 2 2 1 two_pos zero_le_two zero_le_one
                (eq_nn (2953 / 10000) (by norm_num1) (by ring1)))
      have hneg : (8 - 4 * Real.sqrt 2) * δb - (16 - 10 * Real.sqrt 2) < 0 :=
        lin_lt2 (mul_lt_mul_of_pos_left hδb.2 h48) hs2u.le 1 (244 / 25) one_pos (by norm_num1)
          (eq_nn (107277 / 62500) (by norm_num1) (by ring1))
      exact lt_trans (add_lt_add_of_le_of_lt (congrArg ((3 - 2 * Real.sqrt 2) * ·) hu2).le hv2)
        (sub_neg.mp (by rw [hpoly]; exact mul_neg_of_pos_of_neg hδb.1 hneg))
    · change planeDist (symGridG (g.1, g.2 + 1)) (symGridH (stripBijection g)) < minimaxBound
      rw [hsub3, hP0]
      apply local_dist_lt_minimaxBound; push_cast
      have hu : (phaseB g * Real.sqrt 2 + 0 * (Real.sqrt 2 + 1) - 0) ^ 2 <
          (3 / 4) ^ 2 :=
        sq_lt_of_bounds (lin_lt1 hbs_l 1 one_pos (eq_nn (343 / 250) (by norm_num1) (by ring1)))
          (lin_lt1 hbs_ur 1 one_pos (eq_nn (107 / 2500) (by norm_num1) (by ring1)))
      have hv : (2 * phaseA g - phaseB g * Real.sqrt 2 + 0 * (Real.sqrt 2 - 1) +
          2) ^ 2 < (7 / 10) ^ 2 :=
        sq_lt_of_bounds
          (lin_lt2 haM.1 hbs_ur.le 2 1 two_pos zero_le_one
              (eq_nn (1241 / 1250) (by norm_num1) (by ring1)))
          (lin_lt2 ha1 hbs_l.le 2 1 two_pos zero_le_one
              (eq_nn (101 / 500) (by norm_num1) (by ring1)))
      refine lt_trans (add_lt_add (mul_lt_mul_of_pos_left hu hc0) hv) ?_
      exact lin_lt1 hs2u (71 / 8) (by norm_num1) (eq_nn (21647 / 80000) (by norm_num1) (by ring1))

private lemma repairQuad_case5 (g : ℤ × ℤ) (hm : phaseM0 g = -1) (ha1 : 13 / 100 < phaseA g)
    (ha2 : phaseA g < 21 / 100) (hb1 : 11 / 25 < phaseB g) :
    let q : Fin 4 → ℤ × ℤ := ![g, (g.1, g.2 + 1), (g.1 - 1, g.2 + 1), (g.1 - 1, g.2)]
    Function.Injective q ∧ q 0 = g ∧
      (∀ i : Fin 4, max |(q i).1 - g.1| |(q i).2 - g.2| ≤ 1) ∧
      (∀ i : Fin 4, max |(stripBijection (q i)).1 - (stripBijection g).1|
        |(stripBijection (q i)).2 - (stripBijection g).2| ≤ 1) ∧
      (∀ i : Fin 4, planeDist (symGridG (q i)) (symGridH (stripBijection (q (i + 1)))) <
        minimaxBound) := by
  intro q
  have div_s2 : ∀ r : ℤ, (r : ℝ) / Real.sqrt 2 = (r : ℝ) * Real.sqrt 2 / 2 := fun r => by
    rw [div_eq_iff sqrt_two_ne_zero]; linear_combination -((r : ℝ) / 2) * sq_sqrt_two
  have hbM := phaseB_mem g
  have hgaM := phaseGa_mem g
  have hs2l : (14142 : ℝ) / 10000 < Real.sqrt 2 :=
    lin_lt1 sqrt_two_bounds.1 1 one_pos (eq_nn (27 / 2000000) (by norm_num1) (by ring1))
  have hs2u : Real.sqrt 2 < 14143 / 10000 :=
    lin_lt1 sqrt_two_bounds.2 1 one_pos (eq_nn (27 / 312500) (by norm_num1) (by ring1))
  have hsq2 := sq_sqrt_two
  have hc0 : 0 < 3 - 2 * Real.sqrt 2 := lin_lt1 hs2u 2 two_pos
      (eq_nn (857 / 5000) (by norm_num1) (by ring1))
  let hb0 : ℤ := stripIdx g + g.1 - g.2 - (stripBijection g).1
  have hm_base := stripBijection_snd_eq g
  have hg00 : (g.1 + 0, g.2 + 0) = g := by ext <;> omega
  rw [hm, Int.cast_neg, Int.cast_one] at hgaM
  have hbs_l : (311 / 500 : ℝ) < phaseB g * Real.sqrt 2 :=
    lt_trans (show (311 / 500 : ℝ) < (11 / 25 : ℝ) * Real.sqrt 2 from
        lin_lt1 hs2l (11 / 25) (by norm_num1) (eq_nn (31 / 125000) (by norm_num1) (by ring1)))
      (mul_lt_mul_of_pos_right hb1 sqrt_two_pos)
  have hbs_u : phaseB g * Real.sqrt 2 < Real.sqrt 2 / 2 :=
    lin_lt1 (mul_lt_mul_of_pos_right hbM.2 sqrt_two_pos) 1 one_pos (le_of_eq (by ring1))
  have hbs_ur : phaseB g * Real.sqrt 2 < 7072 / 10000 :=
    lin_lt2 hbs_u hs2u.le 1 (1 / 2) one_pos (by norm_num1)
        (eq_nn (1 / 20000) (by norm_num1) (by ring1))
  have hchk : ∀ a b : ℤ, (-1 ≤ a - b ∧ a - b ≤ 1) → |a - b| ≤ 1 :=
    fun _ _ h => abs_le.mpr h
  have hadk : -1 / 2 ≤ phaseA g - (Real.sqrt 2 - 1) ∧ phaseA g - (Real.sqrt 2 - 1) < 1 / 2 :=
    ⟨lin_le2 ha1.le hs2u.le 1 1 zero_le_one zero_le_one
        (eq_nn (2157 / 10000) (by norm_num1) (by ring1)),
     lin_lt2 ha2 hs2l.le 1 1 one_pos zero_le_one (eq_nn (3521 / 5000) (by norm_num1) (by ring1))⟩
  have hbkp : -1 / 2 ≤ phaseB g - Real.sqrt 2 / 2 ∧ phaseB g - Real.sqrt 2 / 2 < 1 / 2 :=
    ⟨lin_le2 hb1.le hs2u.le 1 (1 / 2) zero_le_one (by norm_num1)
        (eq_nn (4657 / 20000) (by norm_num1) (by ring1)),
     lin_lt2 hbM.2 hs2l.le 1 (1 / 2) one_pos (by norm_num1)
         (eq_nn (7071 / 10000) (by norm_num1) (by ring1))⟩
  have hgmp : -1 / 2 ≤ phaseA g - phaseB g * Real.sqrt 2 + 2 - Real.sqrt 2 ∧
      phaseA g - phaseB g * Real.sqrt 2 + 2 - Real.sqrt 2 < 1 / 2 :=
    ⟨le_of_lt (lin_lt3 ha1 hbs_ur.le hs2u.le 1 1 1 one_pos zero_le_one zero_le_one
        (eq_nn (1017 / 2000) (by norm_num1) (by ring1))),
     lin_lt2 hgaM.1 hs2l.le 1 1 one_pos zero_le_one (eq_nn (2071 / 5000) (by norm_num1) (by ring1))⟩
  have hP0 : stripBijection g = ((stripBijection g).1 + 0, hb0 + (-1)) := by
    ext
    · simp only [add_zero]
    · rw [hm_base, hm]
  have hP1 : stripBijection (g.1 + 0, g.2 + 1) = ((stripBijection g).1 + 0, hb0 + 0) :=
    local_strip_eval g 0 1 1 0 0
      (by push_cast
          exact ⟨lin_le1 ha1.le 1 zero_le_one (eq_nn (63 / 100) (by norm_num1) (by ring1)),
            lin_lt1 ha2 1 one_pos (eq_nn (29 / 100) (by norm_num1) (by ring1))⟩)
      (by rw [div_s2]; push_cast; exact ⟨lin_le1 hbkp.1 1 zero_le_one (le_of_eq (by ring1)),
            lin_lt1 hbkp.2 1 one_pos (le_of_eq (by ring1))⟩)
      (by push_cast
          exact ⟨lin_le1 hgaM.2.le 1 zero_le_one (le_of_eq (by ring1)),
            lin_lt1 hgaM.1 1 one_pos (le_of_eq (by ring1))⟩)
  have hP2 : stripBijection (g.1 + (-1), g.2 + 1) = ((stripBijection g).1 + (-1), hb0 + 0) :=
    local_strip_eval g (-1) 1 1 (-1) 0
      (by push_cast; exact ⟨lin_le1 hadk.1 1 zero_le_one (le_of_eq (by ring1)),
            lin_lt1 hadk.2 1 one_pos (le_of_eq (by ring1))⟩)
      (by rw [div_s2]; push_cast; exact ⟨lin_le1 hbkp.1 1 zero_le_one (le_of_eq (by ring1)),
            lin_lt1 hbkp.2 1 one_pos (le_of_eq (by ring1))⟩)
      (by push_cast; exact ⟨lin_le1 hgmp.1 1 zero_le_one (le_of_eq (by ring1)),
            lin_lt1 hgmp.2 1 one_pos (le_of_eq (by ring1))⟩)
  have hP3 : stripBijection (g.1 + (-1), g.2 + 0) = ((stripBijection g).1 + (-1), hb0 + (-1)) :=
    local_strip_eval g (-1) 0 0 (-1) (-1)
      (by push_cast; exact ⟨lin_le1 hadk.1 1 zero_le_one (le_of_eq (by ring1)),
            lin_lt1 hadk.2 1 one_pos (le_of_eq (by ring1))⟩)
      (by rw [div_s2]; push_cast
          exact ⟨lin_le1 hb1.le 1 zero_le_one (eq_nn (47 / 50) (by norm_num1) (by ring1)),
            lin_lt1 hbM.2 1 one_pos (le_of_eq (by ring1))⟩)
      (by push_cast; exact ⟨lin_le1 hgmp.1 1 zero_le_one (le_of_eq (by ring1)),
            lin_lt1 hgmp.2 1 one_pos (le_of_eq (by ring1))⟩)
  have hsub1 : (g.1, g.2 + 1) = (g.1 + 0, g.2 + 1) := by ext <;> omega
  have hsub2 : (g.1 - 1, g.2 + 1) = (g.1 + (-1), g.2 + 1) := by ext <;> omega
  have hsub3 : (g.1 - 1, g.2) = (g.1 + (-1), g.2 + 0) := by ext <;> omega
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · exact vec4_inj (fun h => by cases g; injection h; omega)
      (fun h => by cases g; injection h; omega)
      (fun h => by cases g; injection h; omega)
      (fun h => by cases g; injection h; omega)
      (fun h => by cases g; injection h; omega)
      (fun h => by cases g; injection h; omega)
  · intro r
    fin_cases r <;>
      (dsimp only [q, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val];
       exact max_le (hchk _ _ ⟨by omega, by omega⟩) (hchk _ _ ⟨by omega, by omega⟩))
  · intro ⟨r, hr⟩
    interval_cases r
    · change max |(stripBijection g).1 - (stripBijection g).1|
        |(stripBijection g).2 - (stripBijection g).2| ≤ 1
      exact max_le (hchk _ _ ⟨by omega, by omega⟩) (hchk _ _ ⟨by omega, by omega⟩)
    · change max |(stripBijection (g.1, g.2 + 1)).1 - _|
        |(stripBijection (g.1, g.2 + 1)).2 - _| ≤ 1
      rw [hsub1, hP1, hm_base, hm]; dsimp only [hb0]
      exact max_le (hchk _ _ ⟨by omega, by omega⟩) (hchk _ _ ⟨by omega, by omega⟩)
    · change max |(stripBijection (g.1 - 1, g.2 + 1)).1 - _|
        |(stripBijection (g.1 - 1, g.2 + 1)).2 - _| ≤ 1
      rw [hsub2, hP2, hm_base, hm]; dsimp only [hb0]
      exact max_le (hchk _ _ ⟨by omega, by omega⟩) (hchk _ _ ⟨by omega, by omega⟩)
    · change max |(stripBijection (g.1 - 1, g.2)).1 - _|
        |(stripBijection (g.1 - 1, g.2)).2 - _| ≤ 1
      rw [hsub3, hP3, hm_base, hm]; dsimp only [hb0]
      exact max_le (hchk _ _ ⟨by omega, by omega⟩) (hchk _ _ ⟨by omega, by omega⟩)
  · set δb : ℝ := 1 / 2 - phaseB g
    have hδb : 0 < δb ∧ δb < 3 / 50 :=
      ⟨sub_pos.mpr hbM.2, lin_lt1 hb1 1 one_pos (le_of_eq (by unfold δb; ring1))⟩
    have hbs_eq : phaseB g * Real.sqrt 2 = Real.sqrt 2 / 2 - δb * Real.sqrt 2 := by
      unfold δb; ring1
    have hδs1 : 0 < δb * Real.sqrt 2 := mul_pos hδb.1 sqrt_two_pos
    have hδs2 : δb * Real.sqrt 2 < 213 / 2500 :=
      lt_trans (mul_lt_mul_of_pos_right hδb.2 sqrt_two_pos)
        (show (3 / 50 : ℝ) * Real.sqrt 2 < 213 / 2500 from
          lin_lt1 hs2u (3 / 50) (by norm_num1) (eq_nn (171 / 500000) (by norm_num1) (by ring1)))
    have ha_ub : phaseA g < phaseB g * Real.sqrt 2 - 1 / 2 :=
      lin_lt1 hgaM.1 1 one_pos (le_of_eq (by ring1))
    have h48 : (0 : ℝ) < 8 - 4 * Real.sqrt 2 := lin_lt1 hs2u 4 (by norm_num1)
        (eq_nn (5857 / 2500) (by norm_num1) (by ring1))
    intro r
    fin_cases r
    · change planeDist (symGridG g) (symGridH (stripBijection (g.1, g.2 + 1))) < minimaxBound
      rw [hsub1, hP1]; conv_lhs => arg 1; arg 1; rw [← hg00]
      apply local_dist_lt_minimaxBound; push_cast
      have hu : (phaseB g * Real.sqrt 2 + 0 * (Real.sqrt 2 + 1) - 0) ^ 2 <
          (3 / 4) ^ 2 :=
        sq_lt_of_bounds (lin_lt1 hbs_l 1 one_pos (eq_nn (343 / 250) (by norm_num1) (by ring1)))
          (lin_lt1 hbs_ur 1 one_pos (eq_nn (107 / 2500) (by norm_num1) (by ring1)))
      have hv : (2 * phaseA g - phaseB g * Real.sqrt 2 + 0 * (Real.sqrt 2 - 1) +
          0) ^ 2 < (1 / 2) ^ 2 :=
        sq_lt_of_bounds
          (lin_lt2 ha1 hbs_ur.le 2 1 two_pos zero_le_one
              (eq_nn (33 / 625) (by norm_num1) (by ring1)))
          (lin_lt2 ha2 hbs_l.le 2 1 two_pos zero_le_one
              (eq_nn (351 / 500) (by norm_num1) (by ring1)))
      refine lt_trans (add_lt_add (mul_lt_mul_of_pos_left hu hc0) hv) ?_
      exact lin_lt1 hs2u (71 / 8) (by norm_num1) (eq_nn (40847 / 80000) (by norm_num1) (by ring1))
    · change planeDist (symGridG (g.1, g.2 + 1))
          (symGridH (stripBijection (g.1 - 1, g.2 + 1))) < minimaxBound
      rw [hsub1, hsub2, hP2]
      apply local_dist_lt_minimaxBound; push_cast
      have hueq : (phaseB g * Real.sqrt 2 + 1 * (Real.sqrt 2 + 1) - 1) ^ 2 =
          (3 * Real.sqrt 2 / 2 - δb * Real.sqrt 2) ^ 2 := by rw [hbs_eq]; ring1
      have hv : (2 * phaseA g - phaseB g * Real.sqrt 2 + -1 * (Real.sqrt 2 - 1) +
          1) ^ 2 < (1 - Real.sqrt 2 / 2 - δb * Real.sqrt 2) ^ 2 :=
        sq_lt_of_bounds
          (by rw [hbs_eq]; exact lin_lt2 ha1 hs2u.le 2 2 two_pos zero_le_two
                (eq_nn (2157 / 5000) (by norm_num1) (by ring1)))
          (by rw [hbs_eq] at ha_ub ⊢; exact lin_lt1 ha_ub 2 two_pos (le_of_eq (by ring1)))
      have hpoly : (3 - 2 * Real.sqrt 2) * (3 * Real.sqrt 2 / 2 - δb * Real.sqrt 2) ^ 2 +
          (1 - Real.sqrt 2 / 2 - δb * Real.sqrt 2) ^ 2 - (15 - 10 * Real.sqrt 2) =
          δb * ((8 - 4 * Real.sqrt 2) * δb - (16 - 10 * Real.sqrt 2)) := by
        ring_nf; simp only [sqrt_two_pows.1, sqrt_two_pows.2.1]; ring1
      have hneg : (8 - 4 * Real.sqrt 2) * δb - (16 - 10 * Real.sqrt 2) < 0 :=
        lin_lt2 (mul_lt_mul_of_pos_left hδb.2 h48) hs2u.le 1 (244 / 25) one_pos (by norm_num1)
          (eq_nn (107277 / 62500) (by norm_num1) (by ring1))
      exact lt_trans (add_lt_add_of_le_of_lt (congrArg ((3 - 2 * Real.sqrt 2) * ·) hueq).le hv)
        (sub_neg.mp (by rw [hpoly]; exact mul_neg_of_pos_of_neg hδb.1 hneg))
    · change planeDist (symGridG (g.1 - 1, g.2 + 1))
          (symGridH (stripBijection (g.1 - 1, g.2))) < minimaxBound
      rw [hsub2, hsub3, hP3]
      apply local_dist_lt_minimaxBound; push_cast
      have hueq : (phaseB g * Real.sqrt 2 + 0 * (Real.sqrt 2 + 1) - 0) ^ 2 =
          (Real.sqrt 2 / 2 - δb * Real.sqrt 2) ^ 2 := by rw [hbs_eq]; ring1
      have hv : (2 * phaseA g - phaseB g * Real.sqrt 2 + -2 * (Real.sqrt 2 - 1) +
          2) ^ 2 < (3 - 3 * Real.sqrt 2 / 2 - δb * Real.sqrt 2) ^ 2 :=
        sq_lt_of_bounds
          (by rw [hbs_eq]
              exact lin_lt2 ha1 hs2u.le 2 4 two_pos (by norm_num1)
                  (eq_nn (4007 / 2500) (by norm_num1) (by ring1)))
          (by rw [hbs_eq] at ha_ub ⊢; exact lin_lt1 ha_ub 2 two_pos (le_of_eq (by ring1)))
      have hpoly : (3 - 2 * Real.sqrt 2) * (Real.sqrt 2 / 2 - δb * Real.sqrt 2) ^ 2 +
          (3 - 3 * Real.sqrt 2 / 2 - δb * Real.sqrt 2) ^ 2 - (15 - 10 * Real.sqrt 2) =
          δb * ((8 - 4 * Real.sqrt 2) * δb - 2 * Real.sqrt 2) := by
        ring_nf; simp only [sqrt_two_pows.1, sqrt_two_pows.2.1]; ring1
      have hneg : (8 - 4 * Real.sqrt 2) * δb - 2 * Real.sqrt 2 < 0 :=
        lin_lt2 (mul_lt_mul_of_pos_left hδb.2 h48) hs2l.le 1 (56 / 25) one_pos (by norm_num1)
          (eq_nn (41997 / 15625) (by norm_num1) (by ring1))
      exact lt_trans (add_lt_add_of_le_of_lt (congrArg ((3 - 2 * Real.sqrt 2) * ·) hueq).le hv)
        (sub_neg.mp (by rw [hpoly]; exact mul_neg_of_pos_of_neg hδb.1 hneg))
    · change planeDist (symGridG (g.1 - 1, g.2)) (symGridH (stripBijection g)) < minimaxBound
      rw [hsub3, hP0]
      apply local_dist_lt_minimaxBound; push_cast
      have hu : (phaseB g * Real.sqrt 2 + -1 * (Real.sqrt 2 + 1) - -1) ^ 2 <
          (4 / 5) ^ 2 :=
        sq_lt_of_bounds (lin_lt2 hbs_l hs2u.le 1 1 one_pos zero_le_one
            (eq_nn (77 / 10000) (by norm_num1) (by ring1)))
          (lin_lt2 hbs_u hs2l.le 1 (1 / 2) one_pos (by norm_num1)
              (eq_nn (15071 / 10000) (by norm_num1) (by ring1)))
      have hv : (2 * phaseA g - phaseB g * Real.sqrt 2 + -1 * (Real.sqrt 2 - 1) +
          1) ^ 2 < (7 / 10) ^ 2 :=
        sq_lt_of_bounds
          (lin_lt3 ha1 hbs_ur.le hs2u.le 2 1 1 two_pos zero_le_one zero_le_one
            (eq_nn (1677 / 2000) (by norm_num1) (by ring1)))
          (lin_lt3 ha2 hbs_l.le hs2l.le 2 1 1 two_pos zero_le_one zero_le_one
            (eq_nn (1581 / 5000) (by norm_num1) (by ring1)))
      exact lt_trans (add_lt_add (mul_lt_mul_of_pos_left hu hc0) hv)
        (show (3 - 2 * Real.sqrt 2) * (4 / 5) ^ 2 + (7 / 10) ^ 2 < 15 - 10 * Real.sqrt 2 from
          lin_lt1 hs2u (218 / 25) (by norm_num1) (eq_nn (32163 / 125000) (by norm_num1) (by ring1)))

private lemma repairQuad_properties (g : ℤ × ℤ) (q : Fin 4 → ℤ × ℤ)
    (hq : repairQuad g = some q) :
    Function.Injective q ∧
    q 0 = g ∧
    (∀ idx : Fin 4, max |(q idx).1 - g.1| |(q idx).2 - g.2| ≤ 1) ∧
    (∀ idx : Fin 4,
      max |(stripBijection (q idx)).1 - (stripBijection g).1|
          |(stripBijection (q idx)).2 - (stripBijection g).2| ≤ 1) ∧
    ∀ idx : Fin 4,
      planeDist (symGridG (q idx)) (symGridH (stripBijection (q (idx + 1)))) < minimaxBound := by
  wlog hpos : (phaseM0 g = 0 ∧ phaseA g < -21 / 50 ∧ -3 / 50 < phaseB g ∧ phaseB g < 3 / 50) ∨
      (phaseM0 g = -1 ∧ phaseA g < -11 / 25 ∧ 11 / 25 < phaseB g) ∨
      (phaseM0 g = -1 ∧ 13 / 100 < phaseA g ∧ phaseA g < 21 / 100 ∧ 11 / 25 < phaseB g)
      generalizing g q
  · have hg : IsBad g := (repairQuad_isSome_iff g).mp ⟨q, hq⟩
    have hbox := bad_phase_six_boxes (phaseA_mem g) (phaseB_mem g)
      ((isBad_iff_phaseDistSq g).mp hg)
    change (phaseM0 g = 0 ∧ _) ∨ _ at hbox
    have hnp : (phaseM0 (-g) = 0 ∧ phaseA (-g) < -21 / 50 ∧
          -3 / 50 < phaseB (-g) ∧ phaseB (-g) < 3 / 50) ∨
        (phaseM0 (-g) = -1 ∧ phaseA (-g) < -11 / 25 ∧ 11 / 25 < phaseB (-g)) ∨
        (phaseM0 (-g) = -1 ∧ 13 / 100 < phaseA (-g) ∧ phaseA (-g) < 21 / 100 ∧
          11 / 25 < phaseB (-g)) := by
      have hp := phase_neg g
      rw [hp.1, hp.2.1, hp.2.2]
      rcases hbox with h1 | ⟨hm, ha, hb1, hb2⟩ | h3 | ⟨hm, ha, hb⟩ | h5 | ⟨hm, ha1, ha2, hb⟩
      · exfalso; exact hpos (Or.inl h1)
      · change phaseM0 g = 0 at hm
        left; exact ⟨by rw [hm]; norm_num, by linarith, by linarith, by linarith⟩
      · exfalso; exact hpos (Or.inr (Or.inl h3))
      · change phaseM0 g = 1 at hm
        right; left; exact ⟨by rw [hm], by linarith, by linarith⟩
      · exfalso; exact hpos (Or.inr (Or.inr h5))
      · change phaseM0 g = 1 at hm
        right; right; exact ⟨by rw [hm], by linarith, by linarith, by linarith⟩
    have hnq := repairQuad_neg g q hq
    obtain ⟨hinj, h0, hG, hH, hD⟩ := this (-g) (fun i => -q i) hnq hnp
    have hodd := stripBijection_leftInverse_and_bijective.2.2.2.2
    refine ⟨fun i j hij => hinj (by simp only [hij]), ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
    · have := congr_arg Neg.neg h0; simpa only [neg_neg] using this
    · have := hG i
      simp only [Prod.fst_neg, Prod.snd_neg,
        show -((q i).1) - -g.1 = -((q i).1 - g.1) by ring,
        show -((q i).2) - -g.2 = -((q i).2 - g.2) by ring, abs_neg] at this
      exact this
    · have := hH i
      simp only [hodd, Prod.fst_neg, Prod.snd_neg,
        show -(stripBijection (q i)).1 - -(stripBijection g).1 =
          -((stripBijection (q i)).1 - (stripBijection g).1) by ring,
        show -(stripBijection (q i)).2 - -(stripBijection g).2 =
          -((stripBijection (q i)).2 - (stripBijection g).2) by ring, abs_neg] at this
      exact this
    · have := hD i
      rw [hodd] at this
      have hiso : planeDist (symGridG (-q i)) (symGridH (-stripBijection (q (i + 1)))) =
          planeDist (symGridG (q i)) (symGridH (stripBijection (q (i + 1)))) := by
        unfold planeDist symGridG symGridH
        congr 1; simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]; ring1
      rwa [hiso] at this
  have hg : IsBad g := (repairQuad_isSome_iff g).mp ⟨q, hq⟩
  have hdef : repairQuad g =
      if phaseM0 g = 0 then
        if phaseA g < 0 then
          some ![g, (g.1 - 1, g.2), (g.1 - 1, g.2 + 1), (g.1, g.2 + 1)]
        else
          some ![g, (g.1 + 1, g.2), (g.1 + 1, g.2 - 1), (g.1, g.2 - 1)]
      else if phaseM0 g = -1 then
        if phaseA g < 0 then
          some ![g, (g.1 + 1, g.2), (g.1 + 1, g.2 + 1), (g.1, g.2 + 1)]
        else
          some ![g, (g.1, g.2 + 1), (g.1 - 1, g.2 + 1), (g.1 - 1, g.2)]
      else
        if 0 < phaseA g then
          some ![g, (g.1 - 1, g.2), (g.1 - 1, g.2 - 1), (g.1, g.2 - 1)]
        else
          some ![g, (g.1, g.2 - 1), (g.1 + 1, g.2 - 1), (g.1 + 1, g.2)] := by
    unfold repairQuad IsBad at *; rw [if_pos hg]; rfl
  rw [hdef] at hq
  rcases hpos with ⟨hm, ha1, hb1, hb2⟩ | ⟨hm, ha1, hb1⟩ | ⟨hm, ha1, ha2, hb1⟩
  · simp only [hm, ↓reduceIte, if_pos (show phaseA g < 0 by linarith only [ha1])] at hq
    injection hq with hq'; rw [← hq']
    exact repairQuad_case1 g hm ha1 hb1 hb2
  · simp only [hm, show ¬((-1 : ℤ) = 0) by norm_num, ↓reduceIte,
      if_pos (show phaseA g < 0 by linarith only [ha1])] at hq
    injection hq with hq'; rw [← hq']
    exact repairQuad_case3 g hm ha1 hb1
  · simp only [hm, show ¬((-1 : ℤ) = 0) by norm_num, ↓reduceIte,
      if_neg (show ¬(phaseA g < 0) by linarith only [ha1])] at hq
    injection hq with hq'; rw [← hq']
    exact repairQuad_case5 g hm ha1 ha2 hb1
private lemma repairQuad_unique {g1 g2 : ℤ × ℤ} {q1 q2 : Fin 4 → ℤ × ℤ} {i1 i2 : Fin 4}
    (hq1 : repairQuad g1 = some q1) (hq2 : repairQuad g2 = some q2)
    (heq : q1 i1 = q2 i2) : g1 = g2 ∧ q1 = q2 ∧ i1 = i2 := by
  have hp1 := repairQuad_properties g1 q1 hq1
  have hp2 := repairQuad_properties g2 q2 hq2
  have hg12 : g1 = g2 := by
    by_contra hne
    have hsep := (bad_pair_separation_core
      ((repairQuad_isSome_iff g1).mp ⟨q1, hq1⟩)
      ((repairQuad_isSome_iff g2).mp ⟨q2, hq2⟩) hne).1
    have hb1 := max_le_iff.mp (hp1.2.2.1 i1)
    have hb2 := max_le_iff.mp (hp2.2.2.1 i2)
    rw [heq] at hb1
    have := abs_le.mp hb1.1; have := abs_le.mp hb1.2
    have := abs_le.mp hb2.1; have := abs_le.mp hb2.2
    have hd1 : |g1.1 - g2.1| ≤ 2 := abs_le.mpr ⟨by omega, by omega⟩
    have hd2 : |g1.2 - g2.2| ≤ 2 := abs_le.mpr ⟨by omega, by omega⟩
    linarith [max_le hd1 hd2]
  subst hg12
  rw [hq1] at hq2; injection hq2 with hqq; subst hqq
  exact ⟨rfl, rfl, hp1.1 heq⟩

private lemma repairedBijection_of_quad {g0 : ℤ × ℤ} {q : Fin 4 → ℤ × ℤ} (idx : Fin 4)
    (hq : repairQuad g0 = some q) :
    repairedBijection (q idx) = stripBijection (q (idx + 1)) := by
  have hex : ∃ g1 q1 i1, repairQuad g1 = some q1 ∧ q1 i1 = q idx := ⟨g0, q, idx, hq, rfl⟩
  unfold repairedBijection
  rw [dif_pos hex]
  have hspec := hex.choose_spec.choose_spec.choose_spec
  obtain ⟨_, hqq, hii⟩ := repairQuad_unique hspec.1 hq hspec.2
  exact congr_arg stripBijection ((congr_fun hqq _).trans (congr_arg q (by rw [hii])))

private lemma repairedBijection_of_none {g : ℤ × ℤ}
    (hnone : ¬∃ g0 q idx, repairQuad g0 = some q ∧ q idx = g) :
    repairedBijection g = stripBijection g := by
  unfold repairedBijection
  rw [dif_neg hnone]

/-- `repairedBijection` is an odd origin-fixing global bijection `Z^2 -> Z^2` whose transition
permutation `Function.comp stripInverse repairedBijection` has order dividing `4` (a product of
pairwise disjoint unit-square four-cycles, OEIS A307731). -/
theorem repairedBijection_bijective_and_symmetries :
    Function.Bijective repairedBijection ∧
    repairedBijection (0, 0) = (0, 0) ∧
    (∀ g : ℤ × ℤ, repairedBijection (-g) = -repairedBijection g) ∧
    ∀ g : ℤ × ℤ, ((stripInverse ∘ repairedBijection)^[4]) g = g := by
  have hstrip := stripBijection_leftInverse_and_bijective
  set σ : ℤ × ℤ → ℤ × ℤ := stripInverse ∘ repairedBijection
  have hσ_quad : ∀ {g0 q} (idx : Fin 4), repairQuad g0 = some q → σ (q idx) = q (idx + 1) := by
    intro g0 q idx hq
    simp only [σ, Function.comp_apply, repairedBijection_of_quad idx hq]; exact hstrip.1 _
  have hσ_none : ∀ {g}, (¬∃ g0 q idx, repairQuad g0 = some q ∧ q idx = g) → σ g = g := by
    intro g hn
    simp only [σ, Function.comp_apply, repairedBijection_of_none hn]; exact hstrip.1 _
  have hσ4 : ∀ g : ℤ × ℤ, (σ^[4]) g = g := by
    intro g
    by_cases hex : ∃ g0 q idx, repairQuad g0 = some q ∧ q idx = g
    · rcases hex with ⟨g0, q, idx, hq, rfl⟩
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
        hσ_quad _ hq, add_assoc]
      have h4 : (1 : Fin 4) + (1 + (1 + 1)) = 0 := rfl
      rw [h4, add_zero]
    · simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hσ_none hex]
  have hσ_bij : Function.Bijective σ := by
    refine ⟨fun x y hxy => ?_, fun y => ⟨(σ^[3]) y, ?_⟩⟩
    · have := congr_arg (σ^[3]) hxy
      simpa only [← Function.iterate_succ_apply σ 3, hσ4] using this
    · simpa only [← Function.iterate_succ_apply' σ 3] using hσ4 y
  have hrep_eq : repairedBijection = stripBijection ∘ σ :=
    funext fun g => (hstrip.2.1 (repairedBijection g)).symm
  have hbij : Function.Bijective repairedBijection := by
    rw [hrep_eq]; exact hstrip.2.2.1.comp hσ_bij
  have hodd : ∀ g : ℤ × ℤ, repairedBijection (-g) = -repairedBijection g := by
    intro g
    by_cases hex : ∃ g0 q idx, repairQuad g0 = some q ∧ q idx = g
    · rcases hex with ⟨g0, q, idx, hq, rfl⟩
      have hnq := repairQuad_neg g0 q hq
      rw [repairedBijection_of_quad idx hq]
      have := repairedBijection_of_quad idx hnq
      simpa only [hstrip.2.2.2.2] using this
    · have hnex : ¬∃ g0 q idx, repairQuad g0 = some q ∧ q idx = -g := by
        rintro ⟨g0, q, idx, hq, heq⟩
        apply hex
        refine ⟨-g0, fun i => -q i, idx, repairQuad_neg g0 q hq, ?_⟩
        simp only [heq, neg_neg]
      rw [repairedBijection_of_none hnex, repairedBijection_of_none hex, hstrip.2.2.2.2]
  have h0 : repairedBijection (0, 0) = (0, 0) := by
    have := hodd (0, 0)
    have hneg0 : (-(0, 0) : ℤ × ℤ) = (0, 0) := rfl
    rw [hneg0] at this
    ext <;> [have := congr_arg Prod.fst this; have := congr_arg Prod.snd this] <;>
      simp only [Prod.fst_neg, Prod.snd_neg] at this <;> omega
  exact ⟨hbij, h0, hodd, hσ4⟩

/-- `repairedBijection` keeps every pair strictly within `minimaxBound = sqrt 5 * sin (pi / 8)`
in the symmetric coordinate frame (OEIS A307731, A386241). -/
theorem repairedBijection_strict_upper_bound (g : ℤ × ℤ) :
    planeDist (symGridG g) (symGridH (repairedBijection g)) < minimaxBound := by
  by_cases hex : ∃ g0 q idx, repairQuad g0 = some q ∧ q idx = g
  · rcases hex with ⟨g0, q, idx, hq, rfl⟩
    rw [repairedBijection_of_quad idx hq]
    exact (repairQuad_properties g0 q hq).2.2.2.2 idx
  · rw [repairedBijection_of_none hex]
    by_contra hge
    have hbad : IsBad g := not_lt.mp hge
    obtain ⟨q, hq⟩ := (repairQuad_isSome_iff g).mpr hbad
    exact hex ⟨g, q, 0, hq, (repairQuad_properties g q hq).2.1⟩

/-- `stdRepairedBijection` is an odd origin-fixing global bijection from `stdGrid` to
`rotQuarterPiGrid` keeping every displacement strictly below `sqrt 5 * sin (pi / 8)`. -/
theorem stdRepairedBijection_strict_upper_bound :
    Function.Bijective stdRepairedBijection ∧
    stdRepairedBijection (0, 0) = (0, 0) ∧
    (∀ g : ℤ × ℤ, stdRepairedBijection (-g) = -stdRepairedBijection g) ∧
    ∀ g : ℤ × ℤ, planeDist (stdGrid g) (rotQuarterPiGrid (stdRepairedBijection g)) <
      minimaxBound := by
  have hrep := repairedBijection_bijective_and_symmetries
  have hrot : Function.Bijective (fun h : ℤ × ℤ => (h.2, -h.1)) :=
    ⟨fun ⟨a, b⟩ ⟨c, d⟩ h => by simp only [Prod.mk.injEq] at h; ext <;> omega,
     fun ⟨a, b⟩ => ⟨(-b, a), by simp only [neg_neg]⟩⟩
  refine ⟨hrot.comp hrep.1, ?_, fun g => ?_, fun g => ?_⟩
  · unfold stdRepairedBijection; rw [hrep.2.1]; simp only [neg_zero]
  · unfold stdRepairedBijection; rw [hrep.2.2.1]; ext <;> simp only [Prod.fst_neg, Prod.snd_neg]
  · unfold stdRepairedBijection
    rw [← symGrid_isometry_rotQuarterPiGrid]
    exact repairedBijection_strict_upper_bound g

/-- The strict upper bound `minimaxBound = sqrt 5 * sin (pi / 8)` is the exact supremum of the
displacements of `repairedBijection` over `Z^2` (OEIS A386241). -/
theorem repairedBijection_sharp_supremum (ε : ℝ) (hε : 0 < ε) :
    ∃ g : ℤ × ℤ, minimaxBound - ε < planeDist (symGridG g) (symGridH (repairedBijection g)) := by
  have hmp := minimaxBound_pos
  rcases lt_or_ge minimaxBound ε with hbig | hsmall
  · exact ⟨(1, 0), lt_of_lt_of_le (sub_neg.mpr hbig) (planeDist_nonneg _ _)⟩
  have hgap : 0 < minimaxBound ^ 2 - (minimaxBound - ε) ^ 2 := by
    have : minimaxBound ^ 2 - (minimaxBound - ε) ^ 2 = ε * (2 * minimaxBound - ε) := by ring1
    rw [this]; exact mul_pos hε (lin_lt2 hmp hsmall 1 1 one_pos zero_le_one (le_of_eq (by ring1)))
  set δ : ℝ := min (1 / 50) ((minimaxBound ^ 2 - (minimaxBound - ε) ^ 2) / 16)
  have hδ : 0 < δ := lt_min (by norm_num1) (by positivity)
  have hδ50 : δ ≤ 1 / 50 := min_le_left _ _
  obtain ⟨g, ha, hb, hm0⟩ := exists_grid_phase_near_neg_half_zero hδ
    (lt_of_le_of_lt hδ50 (by norm_num1))
  have haM := phaseA_mem g
  have habs := abs_lt.mp hb
  have hb_l : -(1 / 50 : ℝ) < phaseB g :=
    lin_lt2 habs.1 hδ50 1 1 one_pos zero_le_one (le_of_eq (by ring1))
  have hb_u : phaseB g < 1 / 50 := lt_of_lt_of_le habs.2 hδ50
  have ha_u : phaseA g < -1 / 2 + 1 / 50 := lt_of_lt_of_le ha (add_le_add le_rfl hδ50)
  have hbs1 : -(1 / 50 : ℝ) * Real.sqrt 2 < phaseB g * Real.sqrt 2 :=
    mul_lt_mul_of_pos_right hb_l sqrt_two_pos
  have hbs2 : phaseB g * Real.sqrt 2 < (1 / 50 : ℝ) * Real.sqrt 2 :=
    mul_lt_mul_of_pos_right hb_u sqrt_two_pos
  have hbad : IsBad g := by
    rw [isBad_iff_phaseDistSq]
    unfold phaseDistSq
    change minimaxBound ^ 2 ≤
      (1 - Real.sqrt 2 / 2) * (phaseB g - (phaseM0 g : ℝ) / Real.sqrt 2) ^ 2 +
        (2 + Real.sqrt 2) / 4 * (2 * phaseA g - phaseB g * Real.sqrt 2 - (phaseM0 g : ℝ)) ^ 2
    rw [hm0, minimaxBound_sq]; simp only [Int.cast_zero, zero_div, sub_zero]
    have h1 : 0 ≤ (1 - Real.sqrt 2 / 2) * phaseB g ^ 2 :=
      mul_nonneg (s2u_lt (1 / 2) (by norm_num1)
          (eq_nn (732233 / 2500000) (by norm_num1) (by ring1))).le (sq_nonneg _)
    have h2 : (93 / 100 : ℝ) ^ 2 < (2 * phaseA g - phaseB g * Real.sqrt 2) ^ 2 := by
      have hneg : 2 * phaseA g - phaseB g * Real.sqrt 2 < -93 / 100 :=
        lin_lt3 ha_u hbs1.le sqrt_two_bounds.2.le 2 1 (1 / 50) two_pos zero_le_one
          (by norm_num1) (eq_nn (107233 / 62500000) (by norm_num1) (by ring1))
      exact sq_lt_sq.mpr (by
        rw [abs_of_pos (by norm_num1), abs_of_neg (lt_trans hneg (by norm_num1))]
        exact lin_lt1 hneg 1 one_pos (le_of_eq (by ring1)))
    have h3 := mul_lt_mul_of_pos_left h2 (by positivity : (0 : ℝ) < (2 + Real.sqrt 2) / 4)
    have h4 : (10 - 5 * Real.sqrt 2) / 4 < (2 + Real.sqrt 2) / 4 * (93 / 100 : ℝ) ^ 2 :=
      s2l_lt (58649 / 40000) (by norm_num1)
          (eq_nn (480415123 / 80000000000) (by norm_num1) (by ring1))
    exact le_trans (lt_trans h4 h3).le (le_add_of_nonneg_left h1)
  have hq : repairQuad g = some ![g, (g.1 - 1, g.2), (g.1 - 1, g.2 + 1), (g.1, g.2 + 1)] := by
    unfold repairQuad IsBad at *
    rw [if_pos hbad]
    change (if phaseM0 g = 0 then if phaseA g < 0 then _ else _ else _) = _
    rw [if_pos hm0, if_pos (lt_trans ha_u (by norm_num1))]
  refine ⟨(g.1 - 1, g.2), ?_⟩
  have hrep : repairedBijection (g.1 - 1, g.2) = stripBijection (g.1 - 1, g.2 + 1) :=
    repairedBijection_of_quad 1 hq
  have hP2 : stripBijection (g.1 + (-1), g.2 + 1) =
      ((stripBijection g).1 + (-1),
       stripIdx g + g.1 - g.2 - (stripBijection g).1 + (-1)) :=
    local_strip_eval g (-1) 1 0 (-1) (-1)
      (by push_cast
          exact ⟨lin_le2 haM.1.le sqrt_two_bounds.2.le 1 1 zero_le_one zero_le_one
              (eq_nn (732233 / 1250000) (by norm_num1) (by ring1)),
            lin_lt2 ha_u sqrt_two_bounds.1.le 1 1 one_pos zero_le_one
                (eq_nn (788427 / 2000000) (by norm_num1) (by ring1))⟩)
      (by simp only [Int.cast_zero, zero_div]; push_cast
          exact ⟨lin_le1 hb_l.le 1 zero_le_one (eq_nn (12 / 25) (by norm_num1) (by ring1)),
            lin_lt1 hb_u 1 one_pos (eq_nn (12 / 25) (by norm_num1) (by ring1))⟩)
      (by push_cast
          exact ⟨(lin_lt3 haM.1 hbs2.le sqrt_two_bounds.2.le 1 1 (51 / 50) one_pos zero_le_one
              (by norm_num1) (eq_nn (34843883 / 62500000) (by norm_num1) (by ring1))).le,
            lin_lt3 ha_u hbs1.le sqrt_two_bounds.1.le 1 1 (49 / 50) one_pos zero_le_one
              (by norm_num1) (eq_nn (36592923 / 100000000) (by norm_num1) (by ring1))⟩)
  have h1 : (g.1 - 1, g.2) = (g.1 + (-1), g.2 + 0) := by ext <;> omega
  have h2 : (g.1 - 1, g.2 + 1) = (g.1 + (-1), g.2 + 1) := by ext <;> omega
  rw [hrep, h1, h2, hP2]
  obtain ⟨hd1, hd2⟩ := local_disp_coords g (-1) 0 (-1) (-1)
  have hsq : planeDist (symGridG (g.1 + (-1), g.2 + 0))
      (symGridH ((stripBijection g).1 + (-1),
        stripIdx g + g.1 - g.2 - (stripBijection g).1 + (-1))) ^ 2 >
      (minimaxBound - ε) ^ 2 := by
    rw [planeDist_sq, hd1, hd2, mul_pow, mul_pow,
      sin_pi_div_eight_sq, cos_pi_div_eight_sq]
    push_cast
    have hδ_le : δ ≤ (minimaxBound ^ 2 - (minimaxBound - ε) ^ 2) / 16 := min_le_right _ _
    have hδgap : 16 * δ ≤ minimaxBound ^ 2 - (minimaxBound - ε) ^ 2 :=
      lin_le1 hδ_le 16 (by norm_num1) (le_of_eq (by ring1))
    have hs22 : Real.sqrt 2 < 2 := s2u_lt 1 one_pos
        (eq_nn (732233 / 1250000) (by norm_num1) (by ring1))
    have hbs_d1 : -2 * δ < phaseB g * Real.sqrt 2 :=
      lin_lt2 (mul_lt_mul_of_pos_right habs.1 sqrt_two_pos)
        (mul_lt_mul_of_pos_left hs22 hδ).le 1 1 one_pos zero_le_one (le_of_eq (by ring1))
    have hu : (phaseB g * Real.sqrt 2 + 0 * (Real.sqrt 2 + 1) - -1) ^ 2 >
        1 - 4 * δ :=
      lin_lt2 (pow_lt_pow_left₀
        (lin_lt1 hbs_d1 1 one_pos (le_of_eq (by ring1)) :
          1 - 2 * δ < phaseB g * Real.sqrt 2 + 0 * (Real.sqrt 2 + 1) - -1)
        (lin_le1 hδ50 2 zero_le_two (eq_nn (24 / 25) (by norm_num1) (by ring1))) two_ne_zero)
        (sq_nonneg δ) 1 4 one_pos (by norm_num1) (le_of_eq (by ring1))
    have hv : (2 * phaseA g - phaseB g * Real.sqrt 2 + -2 * (Real.sqrt 2 - 1) +
        1) ^ 2 > (2 - 2 * Real.sqrt 2) ^ 2 - 8 * δ := by
      have hhi : 2 * phaseA g - phaseB g * Real.sqrt 2 + -2 * (Real.sqrt 2 - 1) +
          1 < -(2 * Real.sqrt 2 - 2 - 4 * δ) :=
        lin_lt2 ha hbs_d1.le 2 1 two_pos zero_le_one (le_of_eq (by ring1))
      have hpos : 0 < 2 * Real.sqrt 2 - 2 - 4 * δ :=
        lin_lt2 sqrt_two_bounds.1 hδ50 2 4 two_pos (by norm_num1)
            (eq_nn (748427 / 1000000) (by norm_num1) (by ring1))
      have hsq1 : (2 * Real.sqrt 2 - 2 - 4 * δ) ^ 2 <
          (2 * phaseA g - phaseB g * Real.sqrt 2 + -2 * (Real.sqrt 2 - 1) +
            1) ^ 2 :=
        sq_lt_sq.mpr (by
          rw [abs_of_pos hpos, abs_of_neg (lt_trans hhi (neg_neg_of_pos hpos))]
          exact lt_neg.mp hhi)
      have hlt : 2 * Real.sqrt 2 - 2 < 1 := s2u_lt 2 two_pos
          (eq_nn (107233 / 625000) (by norm_num1) (by ring1))
      exact lin_lt3 hsq1 (mul_lt_of_lt_one_left (show 0 < 8 * δ by positivity) hlt).le
        (sq_nonneg δ) 1 1 16 one_pos zero_le_one (by norm_num1) (le_of_eq (by ring1))
    have hid : (2 - Real.sqrt 2) / 4 * 1 + (2 + Real.sqrt 2) / 4 * (2 - 2 * Real.sqrt 2) ^ 2 =
        (10 - 5 * Real.sqrt 2) / 4 := by linear_combination Real.sqrt 2 * sq_sqrt_two
    rw [minimaxBound_sq] at hδgap
    have hm1 := mul_lt_mul_of_pos_left hu
      (show 0 < (2 - Real.sqrt 2) / 4 from s2u_lt (1 / 4) (by norm_num1)
          (eq_nn (732233 / 5000000) (by norm_num1) (by ring1)))
    have hm2 := mul_lt_mul_of_pos_left hv (by positivity : (0 : ℝ) < (2 + Real.sqrt 2) / 4)
    have hd1' : (2 - Real.sqrt 2) / 4 * (4 * δ) < 4 * δ :=
      mul_lt_of_lt_one_left (by positivity) (s2l_lt (1 / 4) (by norm_num1)
          (eq_nn (6828427 / 8000000) (by norm_num1) (by ring1)))
    have hd2' : (2 + Real.sqrt 2) / 4 * (8 * δ) < 8 * δ :=
      mul_lt_of_lt_one_left (by positivity) (s2u_lt (1 / 4) (by norm_num1)
          (eq_nn (732233 / 5000000) (by norm_num1) (by ring1)))
    have hsum2 : (2 - Real.sqrt 2) / 4 * (4 * δ) + (2 + Real.sqrt 2) / 4 * (8 * δ) < 16 * δ :=
      lin_lt3 hd1' hd2'.le hδ.le 1 1 4 one_pos zero_le_one (by norm_num1) (le_of_eq (by ring1))
    refine lt_trans ?_ (add_lt_add hm1 hm2)
    exact lin_lt2 hsum2 hδgap 1 1 one_pos zero_le_one (by linear_combination -1 * hid)
  exact (sq_lt_sq₀ (sub_nonneg.mpr hsmall) (planeDist_nonneg _ _)).mp hsq

private lemma not_bad_phaseB_check (x y r' k' : ℤ)
    (h : (x < 0 ∧ r' < 0 ∧
        -1 / 2 ≤ (x : ℝ) * (415 / 1000) + (y : ℝ) - (r' : ℝ) ∧
        (x : ℝ) * (414 / 1000) + (y : ℝ) - (r' : ℝ) < 1 / 2 ∧
        ((3 / 50 ≤ (x : ℝ) - (r' : ℝ) * (707 / 1000) - (k' : ℝ) ∧
          (x : ℝ) - (r' : ℝ) * (7075 / 10000) - (k' : ℝ) ≤ 11 / 25) ∨
         (-11 / 25 ≤ (x : ℝ) - (r' : ℝ) * (707 / 1000) - (k' : ℝ) ∧
          (x : ℝ) - (r' : ℝ) * (7075 / 10000) - (k' : ℝ) ≤ -3 / 50))) ∨
       (0 < x ∧ 0 < r' ∧
        -1 / 2 ≤ (x : ℝ) * (414 / 1000) + (y : ℝ) - (r' : ℝ) ∧
        (x : ℝ) * (415 / 1000) + (y : ℝ) - (r' : ℝ) < 1 / 2 ∧
        ((3 / 50 ≤ (x : ℝ) - (r' : ℝ) * (7075 / 10000) - (k' : ℝ) ∧
          (x : ℝ) - (r' : ℝ) * (707 / 1000) - (k' : ℝ) ≤ 11 / 25) ∨
         (-11 / 25 ≤ (x : ℝ) - (r' : ℝ) * (7075 / 10000) - (k' : ℝ) ∧
          (x : ℝ) - (r' : ℝ) * (707 / 1000) - (k' : ℝ) ≤ -3 / 50)))) :
    ¬(|phaseB (x, y)| < 3 / 50 ∨ 11 / 25 < |phaseB (x, y)|) := by
  have ht1 : (414 : ℝ) / 1000 < Real.sqrt 2 - 1 := s2l_lt 1 one_pos
      (eq_nn (427 / 2000000) (by norm_num1) (by ring1))
  have ht2 : Real.sqrt 2 - 1 < 415 / 1000 := s2u_lt 1 one_pos
      (eq_nn (983 / 1250000) (by norm_num1) (by ring1))
  have hh1 : (707 : ℝ) / 1000 < Real.sqrt 2 / 2 :=
    s2l_lt (1 / 2) (by norm_num1) (eq_nn (427 / 4000000) (by norm_num1) (by ring1))
  have hh2 : Real.sqrt 2 / 2 < 7075 / 10000 :=
    s2u_lt (1 / 2) (by norm_num1) (eq_nn (983 / 2500000) (by norm_num1) (by ring1))
  have mk_band : ∀ {v : ℝ}, (3 / 50 ≤ v ∧ v ≤ 11 / 25) ∨ (-11 / 25 ≤ v ∧ v ≤ -3 / 50) →
      3 / 50 ≤ |v| ∧ |v| ≤ 11 / 25 := by
    rintro v (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [abs_of_pos (lt_of_lt_of_le (by norm_num1) h1)]; exact ⟨h1, h2⟩
    · rw [abs_of_neg (lt_of_le_of_lt h2 (by norm_num1))]
      exact ⟨lin_le1 h2 1 zero_le_one (le_of_eq (by ring1)),
        lin_le1 h1 1 zero_le_one (le_of_eq (by ring1))⟩
  have base : -1 / 2 ≤ (x : ℝ) * (Real.sqrt 2 - 1) + (y : ℝ) - (r' : ℝ) ∧
      (x : ℝ) * (Real.sqrt 2 - 1) + (y : ℝ) - (r' : ℝ) < 1 / 2 ∧
      3 / 50 ≤ |(x : ℝ) - (r' : ℝ) * Real.sqrt 2 / 2 - (k' : ℝ)| ∧
      |(x : ℝ) - (r' : ℝ) * Real.sqrt 2 / 2 - (k' : ℝ)| ≤ 11 / 25 := by
    rw [mul_div_assoc (r' : ℝ)]
    rcases h with ⟨hx, hr, ha1, ha2, hb⟩ | ⟨hx, hr, ha1, ha2, hb⟩
    · have mx1 := mul_lt_mul_of_neg_left ht2 (Int.cast_lt_zero.mpr hx)
      have mx2 := mul_lt_mul_of_neg_left ht1 (Int.cast_lt_zero.mpr hx)
      have mr1 := mul_lt_mul_of_neg_left hh1 (Int.cast_lt_zero.mpr hr)
      have mr2 := mul_lt_mul_of_neg_left hh2 (Int.cast_lt_zero.mpr hr)
      exact ⟨lin_le2 ha1 mx1.le 1 1 zero_le_one zero_le_one (le_of_eq (by ring1)),
        lin_lt2 ha2 mx2.le 1 1 one_pos zero_le_one (le_of_eq (by ring1)),
        mk_band (hb.imp
          (fun g => ⟨lin_le2 g.1 mr1.le 1 1 zero_le_one zero_le_one (le_of_eq (by ring1)),
            lin_le2 g.2 mr2.le 1 1 zero_le_one zero_le_one (le_of_eq (by ring1))⟩)
          (fun g => ⟨lin_le2 g.1 mr1.le 1 1 zero_le_one zero_le_one (le_of_eq (by ring1)),
            lin_le2 g.2 mr2.le 1 1 zero_le_one zero_le_one (le_of_eq (by ring1))⟩))⟩
    · have mx1 := mul_lt_mul_of_pos_left ht1 (Int.cast_pos.mpr hx)
      have mx2 := mul_lt_mul_of_pos_left ht2 (Int.cast_pos.mpr hx)
      have mr1 := mul_lt_mul_of_pos_left hh1 (Int.cast_pos.mpr hr)
      have mr2 := mul_lt_mul_of_pos_left hh2 (Int.cast_pos.mpr hr)
      exact ⟨lin_le2 ha1 mx1.le 1 1 zero_le_one zero_le_one (le_of_eq (by ring1)),
        lin_lt2 ha2 mx2.le 1 1 one_pos zero_le_one (le_of_eq (by ring1)),
        mk_band (hb.imp
          (fun g => ⟨lin_le2 g.1 mr2.le 1 1 zero_le_one zero_le_one (le_of_eq (by ring1)),
            lin_le2 g.2 mr1.le 1 1 zero_le_one zero_le_one (le_of_eq (by ring1))⟩)
          (fun g => ⟨lin_le2 g.1 mr2.le 1 1 zero_le_one zero_le_one (le_of_eq (by ring1)),
            lin_le2 g.2 mr1.le 1 1 zero_le_one zero_le_one (le_of_eq (by ring1))⟩))⟩
  rcases base with ⟨ha1, ha2, hlo, hhi⟩
  have hlt := abs_le.mp hhi
  have hr' : stripIdx (x, y) = r' := nearInt_eq_iff.mpr ⟨ha1, ha2⟩
  have hdiv : (r' : ℝ) / Real.sqrt 2 = (r' : ℝ) * Real.sqrt 2 / 2 := by
    field_simp [sqrt_two_ne_zero]; rw [sq_sqrt_two]
  have hk' : (stripBijection (x, y)).1 = k' := by
    change nearInt ((x : ℝ) - (stripIdx (x, y) : ℝ) / Real.sqrt 2) = k'
    rw [hr', hdiv, nearInt_eq_iff]
    exact ⟨le_trans (by norm_num1) hlt.1, lt_of_le_of_lt hlt.2 (by norm_num1)⟩
  have hb' : phaseB (x, y) = (x : ℝ) - (r' : ℝ) * Real.sqrt 2 / 2 - (k' : ℝ) := by
    unfold phaseB; change (x : ℝ) - (stripIdx (x, y) : ℝ) / Real.sqrt 2 - _ = _
    rw [hr', hk', hdiv]
  rintro (hc | hc)
  · rw [hb'] at hc; exact not_lt_of_ge hlo hc
  · rw [hb'] at hc; exact not_lt_of_ge hhi hc

private lemma not_isBad_of_norm_sq_lt_forty {g : ℤ × ℤ} (hn : g.1 ^ 2 + g.2 ^ 2 < 40) :
    ¬IsBad g := by
  intro hbad
  have div_s2 : ∀ r : ℤ, (r : ℝ) / Real.sqrt 2 = (r : ℝ) * Real.sqrt 2 / 2 := fun r => by
    field_simp [sqrt_two_ne_zero]; rw [sq_sqrt_two]
  have hbox := bad_phase_six_boxes (phaseA_mem g) (phaseB_mem g)
    ((isBad_iff_phaseDistSq g).mp hbad)
  change (phaseM0 g = 0 ∧ _) ∨ _ at hbox
  rcases g with ⟨i, j⟩
  have b6 : ∀ z : ℤ, z ^ 2 < 40 → -6 ≤ z ∧ z ≤ 6 := fun z hz => by
    have : |z| < 7 := by
      by_contra h; have := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 7) (not_lt.mp h) 2
      rw [sq_abs] at this; omega
    have := abs_lt.mp this; exact ⟨by omega, by omega⟩
  have hi6 : -6 ≤ i ∧ i ≤ 6 := b6 i (by have := sq_nonneg j; dsimp only at hn; omega)
  have hj6 : -6 ≤ j ∧ j ≤ 6 := b6 j (by have := sq_nonneg i; dsimp only at hn; omega)
  set r : ℤ := stripIdx (i, j)
  have ha_eq : phaseA (i, j) = (i : ℝ) * (Real.sqrt 2 - 1) + (j : ℝ) - (r : ℝ) := rfl
  have haM := phaseA_mem (i, j)
  have hbM := phaseB_mem (i, j)
  -- Split into |a| > 21/50 (cases C1..C4) vs 13/100 < |a| < 21/100 and |b| > 11/25 (cases C5, C6)
  have hsplit : (21 / 50 < |phaseA (i, j)|) ∨
      (13 / 100 < |phaseA (i, j)| ∧ |phaseA (i, j)| < 21 / 100 ∧ 11 / 25 < |phaseB (i, j)|) := by
    rcases hbox with ⟨_, ha, _, _⟩ | ⟨_, ha, _, _⟩ | ⟨_, ha, _⟩ | ⟨_, ha, _⟩ |
        ⟨_, ha1, ha2, hb⟩ | ⟨_, ha1, ha2, hb⟩
    · left; exact lt_abs.mpr (Or.inr (lin_lt1 ha 1 one_pos (le_of_eq (by ring1))))
    · left; exact lt_abs.mpr (Or.inl ha)
    · left; exact lt_abs.mpr (Or.inr (lin_lt1 ha 1 one_pos
          (eq_nn (1 / 50) (by norm_num1) (by ring1))))
    · left; exact lt_abs.mpr (Or.inl (lt_trans (by norm_num1) ha))
    · right
      rw [abs_of_pos (lt_trans (by norm_num1) ha1), abs_of_pos (lt_trans (by norm_num1) hb)]
      exact ⟨ha1, ha2, hb⟩
    · right
      rw [abs_of_neg (lt_trans ha2 (by norm_num1)), abs_of_neg (lt_trans hb (by norm_num1))]
      exact ⟨lin_lt1 ha2 1 one_pos (le_of_eq (by ring1)),
        lin_lt1 ha1 1 one_pos (le_of_eq (by ring1)),
        lin_lt1 hb 1 one_pos (le_of_eq (by ring1))⟩
  rcases hsplit with habig | ⟨ha1, ha2, hbbig⟩
  · -- Only i = +-6 has (i*(sqrt2 - 1)) mod 1 within 0.08 of 1/2
    have hi_eq : i = -6 ∨ i = 6 := by
      set n : ℤ := r - j
      have h1 : 21 / 50 < |(i : ℝ) * (Real.sqrt 2 - 1) - (n : ℝ)| ∧
          |(i : ℝ) * (Real.sqrt 2 - 1) - (n : ℝ)| < 1 / 2 := by
        have heq : (i : ℝ) * (Real.sqrt 2 - 1) - (n : ℝ) = phaseA (i, j) := by
          rw [ha_eq]; unfold n; push_cast; ring1
        rw [heq]; exact ⟨habig, abs_lt.mpr ⟨by linarith only [haM.1], haM.2⟩⟩
      rcases hi6 with ⟨hi_l, hi_u⟩
      have hn_l : -3 ≤ n := by
        have hlo : (-4 : ℝ) < (n : ℝ) := by
          have h := (abs_lt.mp h1.2).2
          have hi' : (-6 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi_l
          have := mul_le_mul_of_nonneg_right hi' (show 0 ≤ Real.sqrt 2 - 1 from (s2l_lt 1 one_pos
            (eq_nn (828427 / 2000000) (by norm_num1) (by ring1))).le)
          linarith [sqrt_two_bounds.2]
        have : (-4 : ℤ) < n := by exact_mod_cast hlo
        omega
      have hn_u : n ≤ 3 := by
        have hhi : (n : ℝ) < 4 := by
          have h := (abs_lt.mp h1.2).1
          have hi' : (i : ℝ) ≤ 6 := by exact_mod_cast hi_u
          have := mul_le_mul_of_nonneg_right hi' (show 0 ≤ Real.sqrt 2 - 1 from (s2l_lt 1 one_pos
            (eq_nn (828427 / 2000000) (by norm_num1) (by ring1))).le)
          linarith [sqrt_two_bounds.2]
        have : n < 4 := by exact_mod_cast hhi
        omega
      have hint : (4200000 < 4142136 * i - 10000000 * n + 12 ∨
          4142135 * i - 10000000 * n - 10 < -4200000) ∧
          -5000010 < 4142135 * i - 10000000 * n ∧
          4142135 * i - 10000000 * n < 5000010 := by
        have herr : |(4142135 * (i : ℝ) - 10000000 * (n : ℝ)) -
            10000000 * ((i : ℝ) * (Real.sqrt 2 - 1) - (n : ℝ))| ≤ 6 := by
          have heq : (4142135 * (i : ℝ) - 10000000 * (n : ℝ)) -
              10000000 * ((i : ℝ) * (Real.sqrt 2 - 1) - (n : ℝ)) =
              -(i : ℝ) * (10000000 * Real.sqrt 2 - 14142135) := by ring1
          rw [heq, abs_mul, abs_neg,
              abs_of_pos (show 0 < 10000000 * Real.sqrt 2 - 14142135 from s2l_lt 10000000
                (by norm_num1) (le_of_eq (by ring1)))]
          have hi_abs : |(i : ℝ)| ≤ 6 := abs_le.mpr ⟨by exact_mod_cast hi_l, by exact_mod_cast hi_u⟩
          linarith [mul_le_mul hi_abs (show 10000000 * Real.sqrt 2 - 14142135 ≤ 1 by
            linarith [sqrt_two_bounds.2]) (by linarith [sqrt_two_bounds.1]) (by norm_num1)]
        have he := abs_le.mp herr
        have h2 := abs_lt.mp h1.2
        refine ⟨?_, (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith only [he.1, h2.1]),
          (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith only [he.2, h2.2])⟩
        rcases lt_abs.mp h1.1 with hk | hk
        · left
          have : (4200000 : ℝ) < 4142136 * (i : ℝ) - 10000000 * (n : ℝ) + 12 := by
            have hni : -(i : ℝ) ≤ 6 := by exact_mod_cast (show -i ≤ 6 by omega)
            linarith only [he.1, hk, hni]
          exact_mod_cast this
        · right
          have : 4142135 * (i : ℝ) - 10000000 * (n : ℝ) - 10 < -4200000 := by
            linarith only [he.2, hk]
          exact_mod_cast this
      clear * - hi_l hi_u hint
      interval_cases i <;> (first | (left; rfl) | (right; rfl) | omega)
    have hj_abs : |j| < 2 := by
      have hj2 : j ^ 2 < 4 := by dsimp only at hn; rcases hi_eq with rfl | rfl <;> linarith
      by_contra h; have := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 2) (not_lt.mp h) 2
      rw [sq_abs] at this; omega
    have hj_l : -1 ≤ j := by have := abs_lt.mp hj_abs; omega
    have hj_u : j ≤ 1 := by have := abs_lt.mp hj_abs; omega
    have hb_cond : |phaseB (i, j)| < 3 / 50 ∨ 11 / 25 < |phaseB (i, j)| := by
      rcases hbox with ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ |
          ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
      · left; exact abs_lt.mpr ⟨by simpa only [neg_div] using h1, h2⟩
      · left; exact abs_lt.mpr ⟨by simpa only [neg_div] using h1, h2⟩
      · right; exact lt_abs.mpr (Or.inl h)
      · right; exact lt_abs.mpr (Or.inr (lin_lt1 h 1 one_pos (le_of_eq (by ring1))))
      · right; exact lt_abs.mpr (Or.inl h)
      · right; exact lt_abs.mpr (Or.inr (lin_lt1 h 1 one_pos (le_of_eq (by ring1))))
    rcases hi_eq with rfl | rfl <;> interval_cases j
    · exact not_bad_phaseB_check (-6) (-1) (-3) (-4) (by norm_num) hb_cond
    · exact not_bad_phaseB_check (-6) 0 (-2) (-5) (by norm_num) hb_cond
    · exact not_bad_phaseB_check (-6) 1 (-1) (-5) (by norm_num) hb_cond
    · exact not_bad_phaseB_check 6 (-1) 1 5 (by norm_num) hb_cond
    · exact not_bad_phaseB_check 6 0 2 5 (by norm_num) hb_cond
    · exact not_bad_phaseB_check 6 1 3 4 (by norm_num) hb_cond
  · -- Cases C5, C6: |r| <= 8 and |(r / sqrt2) mod 1| > 11/25 forces r = +-5, then only +-(-2, -4)
    rcases hi6 with ⟨hi_l, hi_u⟩
    rcases hj6 with ⟨hj_l, hj_u⟩
    have hr8_l : -8 ≤ r := by
      have h1 : (-9 : ℝ) < (r : ℝ) := by
        have hi' : (-6 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi_l
        have hj' : (-6 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_l
        have := mul_le_mul_of_nonneg_right hi' (show 0 ≤ Real.sqrt 2 - 1 from (s2l_lt 1 one_pos
          (eq_nn (828427 / 2000000) (by norm_num1) (by ring1))).le)
        linarith [haM.2, sqrt_two_bounds.2]
      have : (-9 : ℤ) < r := by exact_mod_cast h1
      omega
    have hr8_u : r ≤ 8 := by
      have h2 : (r : ℝ) < 9 := by
        have hi' : (i : ℝ) ≤ 6 := by exact_mod_cast hi_u
        have hj' : (j : ℝ) ≤ 6 := by exact_mod_cast hj_u
        have := mul_le_mul_of_nonneg_right hi' (show 0 ≤ Real.sqrt 2 - 1 from (s2l_lt 1 one_pos
          (eq_nn (828427 / 2000000) (by norm_num1) (by ring1))).le)
        linarith [haM.1, sqrt_two_bounds.2]
      have : r < 9 := by exact_mod_cast h2
      omega
    have hr5 : r = -5 ∨ r = 5 := by
      set n : ℤ := (stripBijection (i, j)).1 - i
      have h1 : 11 / 25 < |-(r : ℝ) * Real.sqrt 2 / 2 - (n : ℝ)| ∧
          |-(r : ℝ) * Real.sqrt 2 / 2 - (n : ℝ)| < 1 / 2 := by
        have heq : -(r : ℝ) * Real.sqrt 2 / 2 - (n : ℝ) = phaseB (i, j) := by
          unfold phaseB n; change _ = (i : ℝ) - (r : ℝ) / Real.sqrt 2 - _
          rw [div_s2]; push_cast; ring1
        rw [heq]; exact ⟨hbbig, abs_lt.mpr ⟨by linarith only [hbM.1], hbM.2⟩⟩
      have hn6_l : -6 ≤ n := by
        have hlo : (-7 : ℝ) < (n : ℝ) := by
          have hr' : (r : ℝ) ≤ 8 := by exact_mod_cast hr8_u
          have := mul_le_mul_of_nonneg_right hr' (le_of_lt sqrt_two_pos)
          linarith [(abs_lt.mp h1.2).2, sqrt_two_bounds.2]
        have : (-7 : ℤ) < n := by exact_mod_cast hlo
        omega
      have hn6_u : n ≤ 6 := by
        have hhi : (n : ℝ) < 7 := by
          have hr' : (-8 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr8_l
          have := mul_le_mul_of_nonneg_right hr' (le_of_lt sqrt_two_pos)
          linarith [(abs_lt.mp h1.2).1, sqrt_two_bounds.2]
        have : n < 7 := by exact_mod_cast hhi
        omega
      have hint : (8800000 < -14142135 * r - 20000000 * n + 10 ∨
          -14142135 * r - 20000000 * n - 10 < -8800000) ∧
          -10000010 < -14142135 * r - 20000000 * n ∧
          -14142135 * r - 20000000 * n < 10000010 := by
        have herr : |(-14142135 * (r : ℝ) - 20000000 * (n : ℝ)) -
            20000000 * (-(r : ℝ) * Real.sqrt 2 / 2 - (n : ℝ))| ≤ 8 := by
          have heq : (-14142135 * (r : ℝ) - 20000000 * (n : ℝ)) -
              20000000 * (-(r : ℝ) * Real.sqrt 2 / 2 - (n : ℝ)) =
              (r : ℝ) * (10000000 * Real.sqrt 2 - 14142135) := by ring1
          rw [heq, abs_mul,
              abs_of_pos (show 0 < 10000000 * Real.sqrt 2 - 14142135 from s2l_lt 10000000
                (by norm_num1) (le_of_eq (by ring1)))]
          have hr_a : |(r : ℝ)| ≤ 8 := abs_le.mpr ⟨by exact_mod_cast hr8_l, by exact_mod_cast hr8_u⟩
          linarith [mul_le_mul hr_a (show 10000000 * Real.sqrt 2 - 14142135 ≤ 1 from
            (s2u_lt 10000000 (by norm_num1) (le_of_eq (by ring1))).le)
            (by linarith [sqrt_two_bounds.1]) (by norm_num1)]
        have he := abs_le.mp herr
        have h2 := abs_lt.mp h1.2
        refine ⟨?_, (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith only [he.1, h2.1]),
          (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith only [he.2, h2.2])⟩
        rcases lt_abs.mp h1.1 with hk | hk
        · left; exact (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith only [he.1, hk])
        · right; exact (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith only [he.2, hk])
      clear * - hr8_l hr8_u hn6_l hn6_u hint
      interval_cases r <;> (first | (left; rfl) | (right; rfl) | omega)
    have hij_eq : (i = -2 ∧ j = -4) ∨ (i = 2 ∧ j = 4) := by
      set n : ℤ := r - j
      have h1 : 13 / 100 < |(i : ℝ) * (Real.sqrt 2 - 1) - (n : ℝ)| ∧
          |(i : ℝ) * (Real.sqrt 2 - 1) - (n : ℝ)| < 21 / 100 := by
        have heq : (i : ℝ) * (Real.sqrt 2 - 1) - (n : ℝ) = phaseA (i, j) := by
          rw [ha_eq]; unfold n; push_cast; ring1
        rw [heq]; exact ⟨ha1, ha2⟩
      have hn3_l : -3 ≤ n := by
        have hlo : (-4 : ℝ) < (n : ℝ) := by
          have hi' : (-6 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi_l
          have := mul_le_mul_of_nonneg_right hi' (show 0 ≤ Real.sqrt 2 - 1 from (s2l_lt 1 one_pos
            (eq_nn (828427 / 2000000) (by norm_num1) (by ring1))).le)
          linarith [(abs_lt.mp h1.2).2, sqrt_two_bounds.2]
        have : (-4 : ℤ) < n := by exact_mod_cast hlo
        omega
      have hn3_u : n ≤ 3 := by
        have hhi : (n : ℝ) < 4 := by
          have hi' : (i : ℝ) ≤ 6 := by exact_mod_cast hi_u
          have := mul_le_mul_of_nonneg_right hi' (show 0 ≤ Real.sqrt 2 - 1 from (s2l_lt 1 one_pos
            (eq_nn (828427 / 2000000) (by norm_num1) (by ring1))).le)
          linarith [(abs_lt.mp h1.2).1, sqrt_two_bounds.2]
        have : n < 4 := by exact_mod_cast hhi
        omega
      have hjn : j = r - n := by omega
      have hint : (1300000 < 4142135 * i - 10000000 * n + 10 ∨
          4142135 * i - 10000000 * n - 10 < -1300000) ∧
          -2100010 < 4142135 * i - 10000000 * n ∧
          4142135 * i - 10000000 * n < 2100010 := by
        have herr : |(4142135 * (i : ℝ) - 10000000 * (n : ℝ)) -
            10000000 * ((i : ℝ) * (Real.sqrt 2 - 1) - (n : ℝ))| ≤ 6 := by
          have heq : (4142135 * (i : ℝ) - 10000000 * (n : ℝ)) -
              10000000 * ((i : ℝ) * (Real.sqrt 2 - 1) - (n : ℝ)) =
              -(i : ℝ) * (10000000 * Real.sqrt 2 - 14142135) := by ring1
          rw [heq, abs_mul, abs_neg,
              abs_of_pos (show 0 < 10000000 * Real.sqrt 2 - 14142135 from s2l_lt 10000000
                (by norm_num1) (le_of_eq (by ring1)))]
          have hi_a : |(i : ℝ)| ≤ 6 := abs_le.mpr ⟨by exact_mod_cast hi_l, by exact_mod_cast hi_u⟩
          linarith [mul_le_mul hi_a (show 10000000 * Real.sqrt 2 - 14142135 ≤ 1 from
            (s2u_lt 10000000 (by norm_num1) (le_of_eq (by ring1))).le)
            (by linarith [sqrt_two_bounds.1]) (by norm_num1)]
        have he := abs_le.mp herr
        have h2 := abs_lt.mp h1.2
        refine ⟨?_, (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith only [he.1, h2.1]),
          (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith only [he.2, h2.2])⟩
        rcases lt_abs.mp h1.1 with hk | hk
        · left; exact (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith only [he.1, hk])
        · right; exact (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith only [he.2, hk])
      have hin : (i = -2 ∧ n = -1) ∨ (i = 2 ∧ n = 1) := by
        clear * - hi_l hi_u hn3_l hn3_u hint
        interval_cases i <;>
          (first | (left; exact ⟨rfl, by omega⟩) | (right; exact ⟨rfl, by omega⟩) | omega)
      dsimp only at hn
      rcases hin with ⟨hi', hn'⟩ | ⟨hi', hn'⟩ <;> rcases hr5 with hr' | hr' <;>
        (rw [hn', hr'] at hjn; rw [hi', hjn] at hn ⊢; omega)
    have eval_not_bad : ¬IsBad (-2, -4) := by
      have hP : stripBijection (-2, -4) = (2, -4) :=
        eval_strip_and_bad (-2) (-4) (-5) 2 (-4)
          (by push_cast; exact ⟨(s2u_lt 2 (by norm_num1)
              (eq_nn (419733 / 625000) (by norm_num1) (by ring1))).le,
                s2l_lt 2 (by norm_num1) (eq_nn (328427 / 1000000) (by norm_num1) (by ring1))⟩)
          (by rw [div_s2]; push_cast
              exact ⟨(s2l_lt (5 / 2) (by norm_num1)
                  (eq_nn (28427 / 800000) (by norm_num1) (by ring1))).le,
                s2u_lt (5 / 2) (by norm_num1) (eq_nn (482233 / 500000) (by norm_num1) (by ring1))⟩)
          (by push_cast; exact ⟨(s2l_lt 2 (by norm_num1)
              (eq_nn (328427 / 1000000) (by norm_num1) (by ring1))).le,
                s2u_lt 2 (by norm_num1) (eq_nn (419733 / 625000) (by norm_num1) (by ring1))⟩)
      unfold IsBad; rw [not_le, hP, planeDist_lt_iff (le_of_lt minimaxBound_pos), minimaxBound_sq]
      simp only [symGridG, symGridH, sin_eq_tan_mul_cos]
      have h1 : (((-2 : ℤ) : ℝ) * Real.cos (Real.pi / 8) -
            ((-4 : ℤ) : ℝ) * ((Real.sqrt 2 - 1) * Real.cos (Real.pi / 8)) -
            (((2 : ℤ) : ℝ) * Real.cos (Real.pi / 8) +
              ((-4 : ℤ) : ℝ) * ((Real.sqrt 2 - 1) * Real.cos (Real.pi / 8)))) ^ 2 +
          (((-2 : ℤ) : ℝ) * ((Real.sqrt 2 - 1) * Real.cos (Real.pi / 8)) +
            ((-4 : ℤ) : ℝ) * Real.cos (Real.pi / 8) -
            (-((2 : ℤ) : ℝ) * ((Real.sqrt 2 - 1) * Real.cos (Real.pi / 8)) +
              ((-4 : ℤ) : ℝ) * Real.cos (Real.pi / 8))) ^ 2 =
          Real.cos (Real.pi / 8) ^ 2 * (-4 + 8 * (Real.sqrt 2 - 1)) ^ 2 := by push_cast; ring1
      have hval : (2 + Real.sqrt 2) / 4 * (-4 + 8 * (Real.sqrt 2 - 1)) ^ 2 =
          40 - 28 * Real.sqrt 2 := by
        linear_combination (16 * Real.sqrt 2 - 16) * sq_sqrt_two
      rw [h1, cos_pi_div_eight_sq, hval]
      exact s2l_lt (107 / 4) (by norm_num1) (eq_nn (2641689 / 8000000) (by norm_num1) (by ring1))
    rcases hij_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact eval_not_bad hbad
    · exact eval_not_bad ((isBad_neg_iff (2, 4)).mpr hbad)

private lemma not_isBad_rem_five :
    ¬IsBad (7, 2) ∧ ¬IsBad (6, 3) ∧ ¬IsBad (5, 5) ∧ ¬IsBad (2, 6) ∧ ¬IsBad (-2, 6) ∧
      ¬IsBad (6, 5) := by
  have hsq := sq_sqrt_two
  have div_s2 : ∀ t : ℝ, t / Real.sqrt 2 = t * Real.sqrt 2 / 2 := fun t => by
    field_simp [sqrt_two_ne_zero]; rw [hsq]
  have kill_a13 : ∀ x y r' : ℤ,
      -(13 / 100 : ℝ) < (x : ℝ) * (Real.sqrt 2 - 1) + (y : ℝ) - (r' : ℝ) →
      (x : ℝ) * (Real.sqrt 2 - 1) + (y : ℝ) - (r' : ℝ) < 13 / 100 →
      ¬IsBad (x, y) := by
    intro x y r' ha1 ha2 hb
    have hr_eq : stripIdx (x, y) = r' :=
      nearInt_eq_iff.mpr ⟨lin_le1 ha1.le 1 zero_le_one (eq_nn (37 / 100) (by norm_num1) (by ring1)),
        lin_lt1 ha2 1 one_pos (eq_nn (37 / 100) (by norm_num1) (by ring1))⟩
    have ha_eq : phaseA (x, y) = (x : ℝ) * (Real.sqrt 2 - 1) + (y : ℝ) - (r' : ℝ) := by
      unfold phaseA; rw [hr_eq]
    have hbx := bad_phase_six_boxes (phaseA_mem (x, y)) (phaseB_mem (x, y))
      ((isBad_iff_phaseDistSq (x, y)).mp hb)
    rw [← ha_eq] at ha1 ha2
    rcases hbx with ⟨_, hA, _, _⟩ | ⟨_, hA, _, _⟩ | ⟨_, hA, _⟩ | ⟨_, hA, _⟩ |
        ⟨_, hA, _, _⟩ | ⟨_, _, hA, _⟩
    · exact not_lt_of_ge (lin_le1 ha1.le 1 zero_le_one (eq_nn (29 / 100) (by norm_num1) (by ring1)))
          hA
    · exact not_lt_of_ge (lin_le1 ha2.le 1 zero_le_one (eq_nn (29 / 100) (by norm_num1) (by ring1)))
          hA
    · exact not_lt_of_ge (lin_le1 ha1.le 1 zero_le_one (eq_nn (31 / 100) (by norm_num1) (by ring1)))
          hA
    · exact not_lt_of_ge (lin_le1 ha2.le 1 zero_le_one (eq_nn (31 / 100) (by norm_num1) (by ring1)))
          hA
    · exact not_lt_of_ge ha2.le hA
    · exact not_lt_of_ge (lin_le1 ha1.le 1 zero_le_one (le_of_eq (by ring1))) hA
  have kill_b_big : ∀ x y r' k' : ℤ,
      -1 / 2 ≤ (x : ℝ) * (Real.sqrt 2 - 1) + (y : ℝ) - (r' : ℝ) →
      (x : ℝ) * (Real.sqrt 2 - 1) + (y : ℝ) - (r' : ℝ) < 1 / 2 →
      3 / 50 < (x : ℝ) - (r' : ℝ) * Real.sqrt 2 / 2 - (k' : ℝ) →
      (x : ℝ) - (r' : ℝ) * Real.sqrt 2 / 2 - (k' : ℝ) < 1 / 2 →
      -1 / 2 ≤ ((y - x : ℤ) : ℝ) + (k' : ℝ) * Real.sqrt 2 →
      ((y - x : ℤ) : ℝ) + (k' : ℝ) * Real.sqrt 2 < 1 / 2 →
      ¬IsBad (x, y) := by
    intro x y r' k' ha1 ha2 hb1 hb2 hm1 hm2 hb
    have hr_eq : stripIdx (x, y) = r' := nearInt_eq_iff.mpr ⟨ha1, ha2⟩
    have ha_eq : phaseA (x, y) = (x : ℝ) * (Real.sqrt 2 - 1) + (y : ℝ) - (r' : ℝ) := by
      unfold phaseA; rw [hr_eq]
    have hk_eq : (stripBijection (x, y)).1 = k' := by
      change nearInt ((x : ℝ) - (stripIdx (x, y) : ℝ) / Real.sqrt 2) = k'
      rw [hr_eq, div_s2, nearInt_eq_iff]
      exact ⟨lin_le1 hb1.le 1 zero_le_one (eq_nn (14 / 25) (by norm_num1) (by ring1)), hb2⟩
    have hb_eq : phaseB (x, y) = (x : ℝ) - (r' : ℝ) * Real.sqrt 2 / 2 - (k' : ℝ) := by
      unfold phaseB; change (x : ℝ) - (stripIdx (x, y) : ℝ) / Real.sqrt 2 - _ = _
      rw [hr_eq, hk_eq, div_s2]
    have hm_eq : phaseM0 (x, y) = 0 := by
      unfold phaseM0; rw [ha_eq, hb_eq, nearInt_eq_iff]; push_cast
      have hid : (x : ℝ) * (Real.sqrt 2 - 1) + (y : ℝ) - (r' : ℝ) -
          ((x : ℝ) - (r' : ℝ) * Real.sqrt 2 / 2 - (k' : ℝ)) * Real.sqrt 2 =
          (y : ℝ) - (x : ℝ) + (k' : ℝ) * Real.sqrt 2 := by
        linear_combination ((r' : ℝ) / 2) * hsq
      push_cast at hm1 hm2; rw [hid]; exact ⟨by simpa only [sub_zero] using hm1,
        by simpa only [sub_zero] using hm2⟩
    have hbx := bad_phase_six_boxes (phaseA_mem (x, y)) (phaseB_mem (x, y))
      ((isBad_iff_phaseDistSq (x, y)).mp hb)
    change (phaseM0 (x, y) = 0 ∧ _) ∨ _ at hbx
    rw [← hb_eq] at hb1
    rcases hbx with ⟨_, _, _, hB2⟩ | ⟨_, _, _, hB2⟩ | ⟨hm, _, _⟩ | ⟨hm, _, _⟩ |
        ⟨hm, _, _, _⟩ | ⟨hm, _, _, _⟩
    · exact not_lt_of_ge hb1.le hB2
    · exact not_lt_of_ge hb1.le hB2
    all_goals (change phaseM0 (x, y) = _ at hm; omega)
  have h26 : ¬IsBad (2, 6) := by
    intro hb
    have hr_eq : stripIdx (2, 6) = 7 := nearInt_eq_iff.mpr (by
      push_cast; exact ⟨le_of_lt (s2l_lt 2 (by norm_num1)
          (eq_nn (328427 / 1000000) (by norm_num1) (by ring1))),
        s2u_lt (2) (by norm_num1) (eq_nn (419733 / 625000) (by norm_num1) (by ring1))⟩)
    have ha_eq : phaseA (2, 6) = 2 * (Real.sqrt 2 - 1) + 6 - 7 := by
      unfold phaseA; rw [hr_eq]; push_cast; rfl
    have hk_eq : (stripBijection (2, 6)).1 = -3 := by
      change nearInt ((2 : ℝ) - (stripIdx (2, 6) : ℝ) / Real.sqrt 2) = -3
      rw [hr_eq, div_s2, nearInt_eq_iff]; push_cast
      exact ⟨le_of_lt (s2u_lt (7 / 2) (by norm_num1)
          (eq_nn (1375631 / 2500000) (by norm_num1) (by ring1))),
        s2l_lt (7 / 2) (by norm_num1) (eq_nn (1798989 / 4000000) (by norm_num1) (by ring1))⟩
    have hb_eq : phaseB (2, 6) = 2 - 7 * Real.sqrt 2 / 2 - -3 := by
      unfold phaseB; change (2 : ℝ) - (stripIdx (2, 6) : ℝ) / Real.sqrt 2 - _ = _
      rw [hr_eq, hk_eq, div_s2]; push_cast; rfl
    have hbx := bad_phase_six_boxes (phaseA_mem (2, 6)) (phaseB_mem (2, 6))
      ((isBad_iff_phaseDistSq (2, 6)).mp hb)
    rcases hbx with ⟨_, hA, _, _⟩ | ⟨_, hA, _, _⟩ | ⟨_, hA, _⟩ | ⟨_, hA, _⟩ |
        ⟨_, hA, _, _⟩ | ⟨_, _, _, hB⟩
    · rw [ha_eq] at hA; exact not_lt_of_gt (s2l_lt 2 (by norm_num1)
          (eq_nn (248427 / 1000000) (by norm_num1) (by ring1))) hA
    · rw [ha_eq] at hA; exact not_lt_of_gt (s2u_lt (2) (by norm_num1)
          (eq_nn (369733 / 625000) (by norm_num1) (by ring1))) hA
    · rw [ha_eq] at hA; exact not_lt_of_gt (s2l_lt 2 (by norm_num1)
          (eq_nn (268427 / 1000000) (by norm_num1) (by ring1))) hA
    · rw [ha_eq] at hA; exact not_lt_of_gt (s2u_lt (2) (by norm_num1)
          (eq_nn (382233 / 625000) (by norm_num1) (by ring1))) hA
    · rw [ha_eq] at hA; exact not_lt_of_gt (s2u_lt (2) (by norm_num1)
          (eq_nn (188483 / 625000) (by norm_num1) (by ring1))) hA
    · rw [hb_eq] at hB; exact not_lt_of_gt (s2u_lt (7 / 2) (by norm_num1)
          (eq_nn (1225631 / 2500000) (by norm_num1) (by ring1))) hB
  have h65 : ¬IsBad (6, 5) := by
    intro hb
    have hr_eq : stripIdx (6, 5) = 7 := nearInt_eq_iff.mpr (by
      push_cast; exact ⟨le_of_lt (s2l_lt 6 (by norm_num1)
          (eq_nn (985281 / 1000000) (by norm_num1) (by ring1))),
        s2u_lt (6) (by norm_num1) (eq_nn (9199 / 625000) (by norm_num1) (by ring1))⟩)
    have ha_eq : phaseA (6, 5) = 6 * (Real.sqrt 2 - 1) + 5 - 7 := by
      unfold phaseA; rw [hr_eq]; push_cast; rfl
    have hk_eq : (stripBijection (6, 5)).1 = 1 := by
      change nearInt ((6 : ℝ) - (stripIdx (6, 5) : ℝ) / Real.sqrt 2) = 1
      rw [hr_eq, div_s2, nearInt_eq_iff]; push_cast
      exact ⟨le_of_lt (s2u_lt (7 / 2) (by norm_num1)
          (eq_nn (1375631 / 2500000) (by norm_num1) (by ring1))),
        s2l_lt (7 / 2) (by norm_num1) (eq_nn (1798989 / 4000000) (by norm_num1) (by ring1))⟩
    have hb_eq : phaseB (6, 5) = 6 - 7 * Real.sqrt 2 / 2 - 1 := by
      unfold phaseB; change (6 : ℝ) - (stripIdx (6, 5) : ℝ) / Real.sqrt 2 - _ = _
      rw [hr_eq, hk_eq, div_s2]; push_cast; rfl
    have hm_eq : phaseM0 (6, 5) = 0 := by
      unfold phaseM0; rw [ha_eq, hb_eq, nearInt_eq_iff]; push_cast
      have hid : 6 * (Real.sqrt 2 - 1) + 5 - 7 - (6 - 7 * Real.sqrt 2 / 2 - 1) * Real.sqrt 2 =
          Real.sqrt 2 - 1 := by linear_combination (7 / 2 : ℝ) * hsq
      rw [hid]; exact ⟨le_of_lt (s2l_lt 1 (by norm_num1)
          (eq_nn (1828427 / 2000000) (by norm_num1) (by ring1))),
        s2u_lt (1) (by norm_num1) (eq_nn (107233 / 1250000) (by norm_num1) (by ring1))⟩
    have hpd := (isBad_iff_phaseDistSq (6, 5)).mp hb
    unfold phaseDistSq at hpd
    have hm0' : nearInt (phaseA (6, 5) - phaseB (6, 5) * Real.sqrt 2) = 0 := hm_eq
    simp only [minimaxBound_sq, hm0', Int.cast_zero, zero_div, sub_zero] at hpd
    have hb_sq : phaseB (6, 5) ^ 2 < (3 / 50 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ (by rw [hb_eq]; exact s2l_lt (7 / 2) (by norm_num1)
                             (eq_nn (38989 / 4000000) (by norm_num1) (by ring1)))
        (le_of_lt (by rw [hb_eq]; exact s2u_lt (7 / 2) (by norm_num1)
                        (eq_nn (125631 / 2500000) (by norm_num1) (by ring1))))
        (by norm_num1)
    have hlin : 2 * phaseA (6, 5) - phaseB (6, 5) * Real.sqrt 2 = 7 * Real.sqrt 2 - 9 := by
      rw [ha_eq, hb_eq]; linear_combination (7 / 2 : ℝ) * hsq
    have hl_sq : (2 * phaseA (6, 5) - phaseB (6, 5) * Real.sqrt 2) ^ 2 < (9 / 10 : ℝ) ^ 2 := by
      rw [hlin]
      exact pow_lt_pow_left₀ (s2u_lt (7) (by norm_num1)
          (eq_nn (631 / 1250000) (by norm_num1) (by ring1)))
        (le_of_lt (s2l_lt 7 (by norm_num1) (eq_nn (1798989 / 2000000) (by norm_num1) (by ring1))))
            (by norm_num1)
    have ht1 := mul_lt_mul_of_pos_left hb_sq
      (s2u_lt (1 / 2) (by norm_num1) (eq_nn (732233 / 2500000) (by norm_num1) (by ring1)) : 0 < 1 -
          Real.sqrt 2 / 2)
    have ht2 := mul_lt_mul_of_pos_left hl_sq (by positivity : (0 : ℝ) < (2 + Real.sqrt 2) / 4)
    refine not_lt_of_ge hpd (lt_trans (add_lt_add ht1 ht2) ?_)
    exact s2u_lt (14507 / 10000) (by norm_num1)
        (eq_nn (497504131 / 12500000000) (by norm_num1) (by ring1))
  refine ⟨kill_a13 7 2 5
      (by push_cast; exact s2l_lt 7 (by norm_num1)
            (eq_nn (58989 / 2000000) (by norm_num1) (by ring1)))
      (by push_cast; exact s2u_lt (7) (by norm_num1)
            (eq_nn (288131 / 1250000) (by norm_num1) (by ring1))),
    kill_b_big 6 3 5 2
      (by push_cast; exact le_of_lt (s2l_lt 6 (by norm_num1)
            (eq_nn (985281 / 1000000) (by norm_num1) (by ring1))))
      (by push_cast; exact s2u_lt (6) (by norm_num1)
            (eq_nn (9199 / 625000) (by norm_num1) (by ring1)))
      (by push_cast; exact s2u_lt (5 / 2) (by norm_num1)
            (eq_nn (202233 / 500000) (by norm_num1) (by ring1)))
      (by push_cast; exact s2l_lt (5 / 2) (by norm_num1)
            (eq_nn (28427 / 800000) (by norm_num1) (by ring1)))
      (by push_cast; exact le_of_lt (s2l_lt 2 (by norm_num1)
            (eq_nn (328427 / 1000000) (by norm_num1) (by ring1))))
      (by push_cast; exact s2u_lt (2) (by norm_num1)
            (eq_nn (419733 / 625000) (by norm_num1) (by ring1))),
    kill_a13 5 5 7
      (by push_cast; exact s2l_lt 5 (by norm_num1)
            (eq_nn (80427 / 400000) (by norm_num1) (by ring1)))
      (by push_cast; exact s2u_lt (5) (by norm_num1)
            (eq_nn (14733 / 250000) (by norm_num1) (by ring1))),
    h26,
    kill_b_big (-2) 6 5 (-6)
      (by push_cast; exact le_of_lt (s2u_lt (2) (by norm_num1)
            (eq_nn (419733 / 625000) (by norm_num1) (by ring1))))
      (by push_cast; exact s2l_lt 2 (by norm_num1)
            (eq_nn (328427 / 1000000) (by norm_num1) (by ring1)))
      (by push_cast; exact s2u_lt (5 / 2) (by norm_num1)
            (eq_nn (202233 / 500000) (by norm_num1) (by ring1)))
      (by push_cast; exact s2l_lt (5 / 2) (by norm_num1)
            (eq_nn (28427 / 800000) (by norm_num1) (by ring1)))
      (by push_cast; exact le_of_lt (s2u_lt (6) (by norm_num1)
            (eq_nn (9199 / 625000) (by norm_num1) (by ring1))))
      (by push_cast; exact s2l_lt 6 (by norm_num1)
            (eq_nn (985281 / 1000000) (by norm_num1) (by ring1))),
    h65⟩

private lemma not_isBad_twelve {i j : ℤ}
    (hrem : (i, j) = (-7, -2) ∨ (i, j) = (7, 2) ∨ (i, j) = (-6, -3) ∨
      (i, j) = (6, 3) ∨ (i, j) = (-5, -5) ∨ (i, j) = (5, 5) ∨ (i, j) = (-2, -6) ∨
      (i, j) = (2, 6) ∨ (i, j) = (-2, 6) ∨ (i, j) = (2, -6) ∨
      (i, j) = (-6, -5) ∨ (i, j) = (6, 5)) (hbad0 : IsBad (i, j)) : False := by
  have mk5 := not_isBad_rem_five
  have neg_bad : ∀ x y : ℤ, IsBad (-x, -y) → IsBad (x, y) := fun x y h =>
    (isBad_neg_iff (x, y)).mp (by simpa only [Prod.neg_mk] using h)
  rcases hrem with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] at hbad0
  · exact mk5.1 (neg_bad 7 2 hbad0)
  · exact mk5.1 hbad0
  · exact mk5.2.1 (neg_bad 6 3 hbad0)
  · exact mk5.2.1 hbad0
  · exact mk5.2.2.1 (neg_bad 5 5 hbad0)
  · exact mk5.2.2.1 hbad0
  · exact mk5.2.2.2.1 (neg_bad 2 6 hbad0)
  · exact mk5.2.2.2.1 hbad0
  · exact mk5.2.2.2.2.1 hbad0
  · exact mk5.2.2.2.2.1 (neg_bad (-2) 6 hbad0)
  · exact mk5.2.2.2.2.2 (neg_bad 6 5 hbad0)
  · exact mk5.2.2.2.2.2 hbad0

private lemma first_viol_rem_ij {i j r0 : ℤ}
    (hge40 : 40 ≤ i ^ 2 + j ^ 2) (hg0_bound : i ^ 2 + j ^ 2 ≤ 63)
    (hsep1' : 4 ≤ |i + 6| ∨ 4 ≤ |j - 2|) (hsep2' : 4 ≤ |i - 6| ∨ 4 ≤ |j + 2|)
    (hj_int : -5000010 < 4142135 * i + 10000000 * j - 10000000 * r0 ∧
      4142135 * i + 10000000 * j - 10000000 * r0 < 5000010)
    (hi_set : i = -7 ∨ i = -6 ∨ i = -5 ∨ i = -2 ∨ i = 2 ∨ i = 5 ∨ i = 6 ∨ i = 7)
    (hr0_set : r0 = -7 ∨ r0 = -5 ∨ r0 = 0 ∨ r0 = 5 ∨ r0 = 7) :
    (i, j) = (-7, -2) ∨ (i, j) = (7, 2) ∨ (i, j) = (-6, -3) ∨
    (i, j) = (6, 3) ∨ (i, j) = (-5, -5) ∨ (i, j) = (5, 5) ∨ (i, j) = (-2, -6) ∨
    (i, j) = (2, 6) ∨ (i, j) = (-2, 6) ∨ (i, j) = (2, -6) ∨
    (i, j) = (-6, -5) ∨ (i, j) = (6, 5) := by
  have hj_lo : ∀ b : ℤ, b ^ 2 < j ^ 2 → j ≤ -(b + 1) ∨ b + 1 ≤ j := fun b h => by
    by_contra hc; push Not at hc
    have hab : |j| ≤ b := abs_le.mpr ⟨by omega, by omega⟩
    have hpw := pow_le_pow_left₀ (abs_nonneg j) hab 2
    rw [sq_abs] at hpw; omega
  have hj_hi : ∀ b : ℤ, 0 ≤ b → j ^ 2 < (b + 1) ^ 2 → -b ≤ j ∧ j ≤ b := fun b hb h => by
    have hab : |j| < b + 1 := by
      by_contra hc; push Not at hc
      have hpw := pow_le_pow_left₀ (by omega : 0 ≤ b + 1) hc 2
      rw [sq_abs] at hpw; omega
    have hlt := abs_lt.mp hab; omega
  have hs1 : i + 6 ≤ -4 ∨ 4 ≤ i + 6 ∨ j - 2 ≤ -4 ∨ 4 ≤ j - 2 := by
    rcases hsep1' with h | h <;> rcases le_abs.mp h with h' | h' <;> omega
  have hs2 : i - 6 ≤ -4 ∨ 4 ≤ i - 6 ∨ j + 2 ≤ -4 ∨ 4 ≤ j + 2 := by
    rcases hsep2' with h | h <;> rcases le_abs.mp h with h' | h' <;> omega
  clear hsep1' hsep2'
  rcases hi_set with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have := hj_hi 3 (by norm_num1) (by omega)
    have hj : j = -2 := by omega
    rw [hj]; left; rfl
  · have := hj_lo 1 (by omega); have := hj_hi 5 (by norm_num1) (by omega)
    have hj : j = -3 ∨ j = -5 := by omega
    rcases hj with rfl | rfl <;> simp only [true_or, or_true]
  · have := hj_lo 3 (by omega); have := hj_hi 6 (by norm_num1) (by omega)
    have hj : j = -5 := by omega
    rw [hj]; simp only [true_or, or_true]
  · have := hj_lo 5 (by omega); have := hj_hi 7 (by norm_num1) (by omega)
    have hj : j = -6 ∨ j = 6 := by omega
    rcases hj with rfl | rfl <;> simp only [true_or, or_true]
  · have := hj_lo 5 (by omega); have := hj_hi 7 (by norm_num1) (by omega)
    have hj : j = -6 ∨ j = 6 := by omega
    rcases hj with rfl | rfl <;> simp only [true_or, or_true]
  · have := hj_lo 3 (by omega); have := hj_hi 6 (by norm_num1) (by omega)
    have hj : j = 5 := by omega
    rw [hj]; simp only [true_or, or_true]
  · have := hj_lo 1 (by omega); have := hj_hi 5 (by norm_num1) (by omega)
    have hj : j = 3 ∨ j = 5 := by omega
    rcases hj with rfl | rfl <;> simp only [true_or, or_true]
  · have := hj_hi 3 (by norm_num1) (by omega)
    have hj : j = 2 := by omega
    rw [hj]; right; left; rfl

private lemma not_isBad_annulus {g0 : ℤ × ℤ} (hbad0 : IsBad g0)
    (hge40 : 40 ≤ g0.1 ^ 2 + g0.2 ^ 2) (hg0_bound : g0.1 ^ 2 + g0.2 ^ 2 ≤ 58)
    (hsep1 : 4 ≤ max |g0.1 - -6| |g0.2 - 2|)
    (hsep2 : 4 ≤ max |g0.1 - 6| |g0.2 - -2|) : False := by
  -- Show no bad g0 exists with 40 <= g0.1^2 + g0.2^2 <= 58 and L_inf >= 4 from +-(-6, 2)
  rcases g0 with ⟨i, j⟩
  have b7 : ∀ z : ℤ, z ^ 2 ≤ 63 → -7 ≤ z ∧ z ≤ 7 := fun z hz => by
    have : |z| < 8 := by
      by_contra h; have := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 8) (not_lt.mp h) 2
      rw [sq_abs] at this; omega
    have := abs_lt.mp this; exact ⟨by omega, by omega⟩
  have hi7 : -7 ≤ i ∧ i ≤ 7 := b7 i (by have := sq_nonneg j; dsimp only at hg0_bound; omega)
  have hj7 : -7 ≤ j ∧ j ≤ 7 := b7 j (by have := sq_nonneg i; dsimp only at hg0_bound; omega)
  have hbox0 := bad_phase_six_boxes (phaseA_mem (i, j)) (phaseB_mem (i, j))
    ((isBad_iff_phaseDistSq (i, j)).mp hbad0)
  change (phaseM0 (i, j) = 0 ∧ _) ∨ _ at hbox0
  have ha_chk : 13 / 100 < |phaseA (i, j)| ∧ |phaseA (i, j)| < 21 / 100 ∨
      21 / 50 < |phaseA (i, j)| := by
    rcases hbox0 with ⟨_, h, _, _⟩ | ⟨_, h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ |
        ⟨_, h1, h2, _⟩ | ⟨_, h1, h2, _⟩
    · right; exact lt_abs.mpr (Or.inr (lin_lt1 h 1 one_pos (le_of_eq (by ring1))))
    · right; exact lt_abs.mpr (Or.inl h)
    · right; exact lt_abs.mpr (Or.inr (lin_lt1 h 1 one_pos
          (eq_nn (1 / 50) (by norm_num1) (by ring1))))
    · right; exact lt_abs.mpr (Or.inl (lt_trans (by norm_num1) h))
    · left; rw [abs_of_pos (lt_trans (by norm_num1) h1)]; exact ⟨h1, h2⟩
    · left; rw [abs_of_neg (lt_trans h2 (by norm_num1))]
      exact ⟨lin_lt1 h2 1 one_pos (le_of_eq (by ring1)),
        lin_lt1 h1 1 one_pos (le_of_eq (by ring1))⟩
  -- For |i| <= 7, 21/50 < |a| forces |i| = 6; 13/100 < |a| < 21/100 forces |i| in {2, 5, 7}
  rcases hi7 with ⟨hi7_l, hi7_u⟩
  rcases hj7 with ⟨hj7_l, hj7_u⟩
  have hi_set : i = -7 ∨ i = -6 ∨ i = -5 ∨ i = -2 ∨ i = 2 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
    set n : ℤ := stripIdx (i, j) - j
    have heq : (i : ℝ) * (Real.sqrt 2 - 1) - (n : ℝ) = phaseA (i, j) := by
      unfold phaseA n; push_cast; ring1
    have haM := phaseA_mem (i, j)
    rw [← heq] at ha_chk
    have hn3_l : -3 ≤ n := by
      have h1 : (-4 : ℝ) < (n : ℝ) := by
        have hi' : (-7 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi7_l
        have := mul_le_mul_of_nonneg_right hi' (show 0 ≤ Real.sqrt 2 - 1 from
          (s2l_lt 1 one_pos (eq_nn (828427 / 2000000) (by norm_num1) (by ring1))).le)
        linarith [haM.2, sqrt_two_bounds.2]
      have : (-4 : ℤ) < n := by exact_mod_cast h1
      omega
    have hn3_u : n ≤ 3 := by
      have h2 : (n : ℝ) < 4 := by
        have hi' : (i : ℝ) ≤ 7 := by exact_mod_cast hi7_u
        have := mul_le_mul_of_nonneg_right hi' (show 0 ≤ Real.sqrt 2 - 1 from
          (s2l_lt 1 one_pos (eq_nn (828427 / 2000000) (by norm_num1) (by ring1))).le)
        linarith [haM.1, sqrt_two_bounds.2]
      have : n < 4 := by exact_mod_cast h2
      omega
    have hltA : |(i : ℝ) * (Real.sqrt 2 - 1) - (n : ℝ)| < 1 / 2 := by
      rw [heq]; exact abs_lt.mpr ⟨by simpa only [neg_div] using haM.1, haM.2⟩
    have hint : ((1300000 < 4142135 * i - 10000000 * n + 10 ∨
          4142135 * i - 10000000 * n - 10 < -1300000) ∧
        -2100010 < 4142135 * i - 10000000 * n ∧
        4142135 * i - 10000000 * n < 2100010 ∨
        4200000 < 4142135 * i - 10000000 * n + 10 ∨
        4142135 * i - 10000000 * n - 10 < -4200000) ∧
        -5000010 < 4142135 * i - 10000000 * n ∧
        4142135 * i - 10000000 * n < 5000010 := by
      have herr : |(4142135 * (i : ℝ) - 10000000 * (n : ℝ)) -
          10000000 * ((i : ℝ) * (Real.sqrt 2 - 1) - (n : ℝ))| ≤ 7 := by
        have heq : (4142135 * (i : ℝ) - 10000000 * (n : ℝ)) -
            10000000 * ((i : ℝ) * (Real.sqrt 2 - 1) - (n : ℝ)) =
            -(i : ℝ) * (10000000 * Real.sqrt 2 - 14142135) := by ring1
        rw [heq, abs_mul, abs_neg,
          abs_of_pos (show 0 < 10000000 * Real.sqrt 2 - 14142135 from s2l_lt 10000000
            (by norm_num1) (le_of_eq (by ring1)))]
        have hi_a : |(i : ℝ)| ≤ 7 :=
          abs_le.mpr ⟨by exact_mod_cast hi7_l, by exact_mod_cast hi7_u⟩
        have hds : 10000000 * Real.sqrt 2 - 14142135 ≤ 1 := (s2u_lt 10000000 (by norm_num1)
          (le_of_eq (by ring1))).le
        simpa only [mul_one] using mul_le_mul hi_a hds
          (s2l_lt 10000000 (by norm_num1) (le_of_eq (by ring1))).le (by norm_num1)
      have he := abs_le.mp herr
      have hlt' := abs_lt.mp hltA
      refine ⟨?_, (Int.cast_lt (R := ℝ)).mp (by
          push_cast; exact lin_lt2 hlt'.1 he.1 10000000 1
            (by norm_num1) zero_le_one (eq_nn 3 (by norm_num1) (by ring1))),
        (Int.cast_lt (R := ℝ)).mp (by
          push_cast; exact lin_lt2 hlt'.2 he.2 10000000 1
            (by norm_num1) zero_le_one (eq_nn 3 (by norm_num1) (by ring1)))⟩
      rcases ha_chk with ⟨h1, h2⟩ | h1
      · left
        have h2' := abs_lt.mp h2
        refine ⟨?_, (Int.cast_lt (R := ℝ)).mp (by
            push_cast; exact lin_lt2 h2'.1 he.1 10000000 1
              (by norm_num1) zero_le_one (eq_nn 3 (by norm_num1) (by ring1))),
          (Int.cast_lt (R := ℝ)).mp (by
            push_cast; exact lin_lt2 h2'.2 he.2 10000000 1
              (by norm_num1) zero_le_one (eq_nn 3 (by norm_num1) (by ring1)))⟩
        rcases lt_abs.mp h1 with hk | hk
        · left; exact (Int.cast_lt (R := ℝ)).mp (by
            push_cast; exact lin_lt2 hk he.1 10000000 1
              (by norm_num1) zero_le_one (eq_nn 3 (by norm_num1) (by ring1)))
        · right; exact (Int.cast_lt (R := ℝ)).mp (by
            push_cast; exact lin_lt2 hk he.2 10000000 1
              (by norm_num1) zero_le_one (eq_nn 3 (by norm_num1) (by ring1)))
      · right
        rcases lt_abs.mp h1 with hk | hk
        · left; exact (Int.cast_lt (R := ℝ)).mp (by
            push_cast; exact lin_lt2 hk he.1 10000000 1
              (by norm_num1) zero_le_one (eq_nn 3 (by norm_num1) (by ring1)))
        · right; exact (Int.cast_lt (R := ℝ)).mp (by
            push_cast; exact lin_lt2 hk he.2 10000000 1
              (by norm_num1) zero_le_one (eq_nn 3 (by norm_num1) (by ring1)))
    clear * - hi7_l hi7_u hint
    interval_cases i <;> omega
  -- Restrict r0 = stripIdx (i, j) by the phase-b box constraint
  have hb_chk : |phaseB (i, j)| < 3 / 50 ∨ 11 / 25 < |phaseB (i, j)| := by
    rcases hbox0 with ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ |
        ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
    · left; exact abs_lt.mpr ⟨by simpa only [neg_div] using h1, h2⟩
    · left; exact abs_lt.mpr ⟨by simpa only [neg_div] using h1, h2⟩
    · right; exact lt_abs.mpr (Or.inl h)
    · right; exact lt_abs.mpr (Or.inr (lin_lt1 h 1 one_pos (le_of_eq (by ring1))))
    · right; exact lt_abs.mpr (Or.inl h)
    · right; exact lt_abs.mpr (Or.inr (lin_lt1 h 1 one_pos (le_of_eq (by ring1))))
  -- For |r0| <= 10, |b| < 3/50 or |b| > 11/25 leaves only r0 in {-7, -5, 0, 5, 7}
  set r0 : ℤ := stripIdx (i, j)
  have hr0_set : r0 = -7 ∨ r0 = -5 ∨ r0 = 0 ∨ r0 = 5 ∨ r0 = 7 := by
    have haM : -1 / 2 < (i : ℝ) * (Real.sqrt 2 - 1) + (j : ℝ) - (r0 : ℝ) ∧
        (i : ℝ) * (Real.sqrt 2 - 1) + (j : ℝ) - (r0 : ℝ) < 1 / 2 :=
      phaseA_mem (i, j)
    have hbM := phaseB_mem (i, j)
    have hr10_l : -10 ≤ r0 := by
      have h1 : (-11 : ℝ) < (r0 : ℝ) := by
        have hi' : (-7 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi7_l
        have hj' : (-7 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj7_l
        have := mul_le_mul_of_nonneg_right hi' (show 0 ≤ Real.sqrt 2 - 1 from
          (s2l_lt 1 one_pos (eq_nn (828427 / 2000000) (by norm_num1) (by ring1))).le)
        linarith [haM.2, sqrt_two_bounds.2]
      have : (-11 : ℤ) < r0 := by exact_mod_cast h1
      omega
    have hr10_u : r0 ≤ 10 := by
      have h2 : (r0 : ℝ) < 11 := by
        have hi' : (i : ℝ) ≤ 7 := by exact_mod_cast hi7_u
        have hj' : (j : ℝ) ≤ 7 := by exact_mod_cast hj7_u
        have := mul_le_mul_of_nonneg_right hi' (show 0 ≤ Real.sqrt 2 - 1 from
          (s2l_lt 1 one_pos (eq_nn (828427 / 2000000) (by norm_num1) (by ring1))).le)
        linarith [haM.1, sqrt_two_bounds.2]
      have : r0 < 11 := by exact_mod_cast h2
      omega
    set n : ℤ := (stripBijection (i, j)).1 - i
    have heq : -(r0 : ℝ) * Real.sqrt 2 / 2 - (n : ℝ) = phaseB (i, j) := by
      have hds : (r0 : ℝ) / Real.sqrt 2 = (r0 : ℝ) * Real.sqrt 2 / 2 := by
        rw [div_eq_iff sqrt_two_ne_zero]; linear_combination -((r0 : ℝ) / 2) * sq_sqrt_two
      unfold phaseB n; change _ = (i : ℝ) - (r0 : ℝ) / Real.sqrt 2 - _
      rw [hds]; push_cast; ring1
    rw [← heq] at hb_chk
    have hlt : |-(r0 : ℝ) * Real.sqrt 2 / 2 - (n : ℝ)| < 1 / 2 := by
      rw [heq]; exact abs_lt.mpr ⟨by simpa only [neg_div] using hbM.1, hbM.2⟩
    have hn8_l : -8 ≤ n := by
      have h1 : (-9 : ℝ) < (n : ℝ) := by
        have hr' : (r0 : ℝ) ≤ 10 := by exact_mod_cast hr10_u
        have := mul_le_mul_of_nonneg_right hr' (le_of_lt sqrt_two_pos)
        linarith [(abs_lt.mp hlt).2, sqrt_two_bounds.2]
      have : (-9 : ℤ) < n := by exact_mod_cast h1
      omega
    have hn8_u : n ≤ 8 := by
      have h2 : (n : ℝ) < 9 := by
        have hr' : (-10 : ℝ) ≤ (r0 : ℝ) := by exact_mod_cast hr10_l
        have := mul_le_mul_of_nonneg_right hr' (le_of_lt sqrt_two_pos)
        linarith [(abs_lt.mp hlt).1, sqrt_two_bounds.2]
      have : n < 9 := by exact_mod_cast h2
      omega
    have hint : ((-1200020 < -14142135 * r0 - 20000000 * n ∧
          -14142135 * r0 - 20000000 * n < 1200020) ∨
        8800000 < -14142135 * r0 - 20000000 * n + 15 ∨
        -14142135 * r0 - 20000000 * n - 15 < -8800000) ∧
        -10000020 < -14142135 * r0 - 20000000 * n ∧
        -14142135 * r0 - 20000000 * n < 10000020 := by
      have herr : |(-14142135 * (r0 : ℝ) - 20000000 * (n : ℝ)) -
          20000000 * (-(r0 : ℝ) * Real.sqrt 2 / 2 - (n : ℝ))| ≤ 10 := by
        have heq : (-14142135 * (r0 : ℝ) - 20000000 * (n : ℝ)) -
            20000000 * (-(r0 : ℝ) * Real.sqrt 2 / 2 - (n : ℝ)) =
            (r0 : ℝ) * (10000000 * Real.sqrt 2 - 14142135) := by ring1
        rw [heq, abs_mul,
          abs_of_pos (show 0 < 10000000 * Real.sqrt 2 - 14142135 from s2l_lt 10000000
            (by norm_num1) (le_of_eq (by ring1)))]
        have hr_a : |(r0 : ℝ)| ≤ 10 :=
          abs_le.mpr ⟨by exact_mod_cast hr10_l, by exact_mod_cast hr10_u⟩
        have hds : 10000000 * Real.sqrt 2 - 14142135 ≤ 1 := (s2u_lt 10000000 (by norm_num1)
          (le_of_eq (by ring1))).le
        simpa only [mul_one] using mul_le_mul hr_a hds
          (s2l_lt 10000000 (by norm_num1) (le_of_eq (by ring1))).le (by norm_num1)
      have he := abs_le.mp herr
      have hlt' := abs_lt.mp hlt
      refine ⟨?_, (Int.cast_lt (R := ℝ)).mp (by
          push_cast; exact lin_lt2 hlt'.1 he.1 20000000 1
            (by norm_num1) zero_le_one (eq_nn 10 (by norm_num1) (by ring1))),
        (Int.cast_lt (R := ℝ)).mp (by
          push_cast; exact lin_lt2 hlt'.2 he.2 20000000 1
            (by norm_num1) zero_le_one (eq_nn 10 (by norm_num1) (by ring1)))⟩
      rcases hb_chk with h | h
      · left
        have h' := abs_lt.mp h
        exact ⟨(Int.cast_lt (R := ℝ)).mp (by
            push_cast; exact lin_lt2 h'.1 he.1 20000000 1
              (by norm_num1) zero_le_one (eq_nn 10 (by norm_num1) (by ring1))),
          (Int.cast_lt (R := ℝ)).mp (by
            push_cast; exact lin_lt2 h'.2 he.2 20000000 1
              (by norm_num1) zero_le_one (eq_nn 10 (by norm_num1) (by ring1)))⟩
      · right
        rcases lt_abs.mp h with hk | hk
        · left; exact (Int.cast_lt (R := ℝ)).mp (by
            push_cast; exact lin_lt2 hk he.1 20000000 1
              (by norm_num1) zero_le_one (eq_nn 5 (by norm_num1) (by ring1)))
        · right; exact (Int.cast_lt (R := ℝ)).mp (by
            push_cast; exact lin_lt2 hk he.2 20000000 1
              (by norm_num1) zero_le_one (eq_nn 5 (by norm_num1) (by ring1)))
    clear * - hr10_l hr10_u hint
    interval_cases r0 <;> omega
  have haM := phaseA_mem (i, j)
  have hj_int : -5000010 < 4142135 * i + 10000000 * j - 10000000 * r0 ∧
      4142135 * i + 10000000 * j - 10000000 * r0 < 5000010 := by
    have herr : |(4142135 * (i : ℝ) + 10000000 * (j : ℝ) - 10000000 * (r0 : ℝ)) -
        10000000 * phaseA (i, j)| ≤ 7 := by
      have heq : (4142135 * (i : ℝ) + 10000000 * (j : ℝ) - 10000000 * (r0 : ℝ)) -
          10000000 * phaseA (i, j) =
          -(i : ℝ) * (10000000 * Real.sqrt 2 - 14142135) := by unfold phaseA; ring1
      rw [heq, abs_mul, abs_neg,
          abs_of_pos (show 0 < 10000000 * Real.sqrt 2 - 14142135 from s2l_lt 10000000
            (by norm_num1) (le_of_eq (by ring1)))]
      have hi_a : |(i : ℝ)| ≤ 7 :=
        abs_le.mpr ⟨by exact_mod_cast hi7_l, by exact_mod_cast hi7_u⟩
      have hds : 10000000 * Real.sqrt 2 - 14142135 ≤ 1 := (s2u_lt 10000000 (by norm_num1)
        (le_of_eq (by ring1))).le
      simpa only [mul_one] using mul_le_mul hi_a hds
          (s2l_lt 10000000 (by norm_num1) (le_of_eq (by ring1))).le (by norm_num1)
    have he := abs_le.mp herr
    exact ⟨(Int.cast_lt (R := ℝ)).mp (by push_cast; linarith [haM.1]),
      (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith [haM.2])⟩
  have hsep1' : 4 ≤ |i + 6| ∨ 4 ≤ |j - 2| := by
    simpa only [sub_neg_eq_add, le_max_iff] using hsep1
  have hsep2' : 4 ≤ |i - 6| ∨ 4 ≤ |j + 2| := by
    simpa only [sub_neg_eq_add, le_max_iff] using hsep2
  have hge40' : 40 ≤ i ^ 2 + j ^ 2 := hge40
  have hle63' : i ^ 2 + j ^ 2 ≤ 63 := by dsimp only at hg0_bound; omega
  exact not_isBad_twelve
    (first_viol_rem_ij hge40' hle63' hsep1' hsep2' hj_int hi_set hr0_set) hbad0

/-- Exact onset of `stripBijection` violations and `repairedBijection` local repairs at Euclidean
norm squared `40`: every `g` with `g.1^2 + g.2^2 < 40` already lies strictly within `minimaxBound`
and satisfies `repairedBijection g = stripBijection g`, whereas `(-6, 2)` and `(6, -2)` violate
`minimaxBound` under `stripBijection` (`(-6, -2)` and `(6, 2)`) and are repaired to `(-6, -3)` and
`(6, 3)` (OEIS A307110, A307731). -/
theorem first_violation_at_norm_sq_forty :
    (∀ g : ℤ × ℤ, g.1 ^ 2 + g.2 ^ 2 < 40 →
      planeDist (symGridG g) (symGridH (stripBijection g)) < minimaxBound ∧
      repairedBijection g = stripBijection g) ∧
    stripBijection (-6, 2) = (-6, -2) ∧
    minimaxBound < planeDist (symGridG (-6, 2)) (symGridH (stripBijection (-6, 2))) ∧
    repairedBijection (-6, 2) = (-6, -3) ∧
    stripBijection (6, -2) = (6, 2) ∧
    repairedBijection (6, -2) = (6, 3) := by
  have hP_m62 : stripBijection (-6, 2) = (-6, -2) :=
    eval_strip_and_bad (-6) 2 0 (-6) (-2)
      (by push_cast; exact ⟨(s2u_lt 6 (by norm_num1)
          (eq_nn (9199 / 625000) (by norm_num1) (by ring1))).le,
            s2l_lt 6 (by norm_num1) (eq_nn (985281 / 1000000) (by norm_num1) (by ring1))⟩)
      (by push_cast; norm_num)
      (by push_cast; exact ⟨(s2u_lt 6 (by norm_num1)
          (eq_nn (9199 / 625000) (by norm_num1) (by ring1))).le,
            s2l_lt 6 (by norm_num1) (eq_nn (985281 / 1000000) (by norm_num1) (by ring1))⟩)
  have hgt_m62 :
      minimaxBound < planeDist (symGridG (-6, 2)) (symGridH (stripBijection (-6, 2))) := by
    rw [hP_m62]
    have hsq : minimaxBound ^ 2 < planeDist (symGridG (-6, 2)) (symGridH (-6, -2)) ^ 2 := by
      rw [planeDist_sq, minimaxBound_sq]
      simp only [symGridG, symGridH, sin_eq_tan_mul_cos]
      have h1 : (((-6 : ℤ) : ℝ) * Real.cos (Real.pi / 8) -
            ((2 : ℤ) : ℝ) * ((Real.sqrt 2 - 1) * Real.cos (Real.pi / 8)) -
            (((-6 : ℤ) : ℝ) * Real.cos (Real.pi / 8) +
              ((-2 : ℤ) : ℝ) * ((Real.sqrt 2 - 1) * Real.cos (Real.pi / 8)))) ^ 2 +
          (((-6 : ℤ) : ℝ) * ((Real.sqrt 2 - 1) * Real.cos (Real.pi / 8)) +
            ((2 : ℤ) : ℝ) * Real.cos (Real.pi / 8) -
            (-((-6 : ℤ) : ℝ) * ((Real.sqrt 2 - 1) * Real.cos (Real.pi / 8)) +
              ((-2 : ℤ) : ℝ) * Real.cos (Real.pi / 8))) ^ 2 =
          Real.cos (Real.pi / 8) ^ 2 * (16 - 12 * Real.sqrt 2) ^ 2 := by push_cast; ring1
      rw [h1, cos_pi_div_eight_sq]
      have hexp : (2 + Real.sqrt 2) / 4 * (16 - 12 * Real.sqrt 2) ^ 2 =
          80 - 56 * Real.sqrt 2 := by
        linear_combination (36 * Real.sqrt 2 - 24) * sq_sqrt_two
      linarith [sqrt_two_bounds.1, sqrt_two_bounds.2]
    have h2 := sq_lt_sq.mp hsq
    rwa [abs_of_pos minimaxBound_pos,
      abs_of_nonneg (planeDist_nonneg (symGridG (-6, 2)) (symGridH (-6, -2)))] at h2
  have hbad_m62 : IsBad (-6, 2) := le_of_lt hgt_m62
  have hbad_62 : IsBad (6, -2) := by
    simpa only [show (-(-6, 2) : ℤ × ℤ) = (6, -2) by rfl] using (isBad_neg_iff (-6, 2)).mpr hbad_m62
  have hq_m62 : repairQuad (-6, 2) = some ![(-6, 2), (-7, 2), (-7, 3), (-6, 3)] := by
    have hr0 : stripIdx (-6, 2) = 0 := nearInt_eq_iff.mpr (by
      push_cast; exact ⟨(s2u_lt 6 (by norm_num1)
          (eq_nn (9199 / 625000) (by norm_num1) (by ring1))).le,
        s2l_lt 6 (by norm_num1) (eq_nn (985281 / 1000000) (by norm_num1) (by ring1))⟩)
    have ha : phaseA (-6, 2) = -6 * (Real.sqrt 2 - 1) + 2 := by
      unfold phaseA; rw [hr0]; push_cast; ring1
    have hb : phaseB (-6, 2) = 0 := by
      unfold phaseB; rw [hr0, hP_m62]; push_cast; norm_num
    have hm0 : phaseM0 (-6, 2) = 0 := by
      unfold phaseM0; rw [ha, hb, nearInt_eq_iff]; push_cast
      exact ⟨(s2u_lt 6 (by norm_num1) (eq_nn (9199 / 625000) (by norm_num1) (by ring1))).le,
        s2l_lt 6 (by norm_num1) (eq_nn (985281 / 1000000) (by norm_num1) (by ring1))⟩
    unfold repairQuad IsBad at *
    rw [if_pos hbad_m62]
    change (if phaseM0 (-6, 2) = 0 then if phaseA (-6, 2) < 0 then _ else _ else _) = _
    rw [if_pos hm0, if_pos (by rw [ha]; exact s2l_lt 6 (by norm_num1)
                                 (eq_nn (485281 / 1000000) (by norm_num1) (by ring1)))]
    rfl
  have hq_62 : repairQuad (6, -2) = some ![(6, -2), (7, -2), (7, -3), (6, -3)] := by
    have h := repairQuad_neg (-6, 2) _ hq_m62
    have hneg_eq : (-(-6, 2) : ℤ × ℤ) = (6, -2) := rfl
    rw [hneg_eq] at h
    rw [h]; congr 1
    funext ⟨r, hr⟩; interval_cases r <;> rfl
  have hP_m72 : stripBijection (-7, 2) = (-6, -3) :=
    eval_strip_and_bad (-7) 2 (-1) (-6) (-3)
      (by push_cast; exact ⟨(s2u_lt 7 (by norm_num1)
          (eq_nn (750631 / 1250000) (by norm_num1) (by ring1))).le,
            s2l_lt 7 (by norm_num1) (eq_nn (798989 / 2000000) (by norm_num1) (by ring1))⟩)
      (by have : ((-1 : ℤ) : ℝ) / Real.sqrt 2 = -Real.sqrt 2 / 2 := by
            field_simp [sqrt_two_ne_zero]; rw [sq_sqrt_two]; ring1
          rw [this]; push_cast
          exact ⟨(s2l_lt (1 / 2) (by norm_num1)
              (eq_nn (828427 / 4000000) (by norm_num1) (by ring1))).le,
            s2u_lt (1 / 2) (by norm_num1) (eq_nn (1982233 / 2500000) (by norm_num1) (by ring1))⟩)
      (by push_cast; exact ⟨(s2u_lt 6 (by norm_num1)
          (eq_nn (9199 / 625000) (by norm_num1) (by ring1))).le,
            s2l_lt 6 (by norm_num1) (eq_nn (985281 / 1000000) (by norm_num1) (by ring1))⟩)
  have hrep_m62 : repairedBijection (-6, 2) = (-6, -3) := by
    have h := repairedBijection_of_quad 0 hq_m62
    exact h.trans hP_m72
  have hP_62 : stripBijection (6, -2) = (6, 2) := by
    have := stripBijection_leftInverse_and_bijective.2.2.2.2 (-6, 2)
    rw [hP_m62] at this; exact this
  have hrep_62 : repairedBijection (6, -2) = (6, 3) := by
    have := repairedBijection_bijective_and_symmetries.2.2.1 (-6, 2)
    rw [hrep_m62] at this; exact this
  refine ⟨fun g hgn => ?_, hP_m62, hgt_m62, hrep_m62, hP_62, hrep_62⟩
  refine ⟨not_le.mp (not_isBad_of_norm_sq_lt_forty hgn), repairedBijection_of_none ?_⟩
  rintro ⟨g0, q, idx, hq, rfl⟩
  have hbad0 : IsBad g0 := (repairQuad_isSome_iff g0).mp ⟨q, hq⟩
  have hnear := (repairQuad_properties g0 q hq).2.2.1 idx
  have hge40 : 40 ≤ g0.1 ^ 2 + g0.2 ^ 2 := by
    by_contra hlt; exact not_isBad_of_norm_sq_lt_forty (by linarith) hbad0
  -- Any g0 within L_inf 1 of q idx (norm^2 < 40) with g0 norm^2 >= 40 satisfies g0 = +-(-6, 2)
  -- or g0 is within L_inf 3 of (-6, 2) or (6, -2), excluded by 4-separation!
  have hg0_bound : g0.1 ^ 2 + g0.2 ^ 2 ≤ 58 := by
    have h1 := abs_le.mp (le_trans (le_max_left _ _) hnear)
    have h2 := abs_le.mp (le_trans (le_max_right _ _) hnear)
    set a := (q idx).1; set b := (q idx).2
    have b6 : ∀ z : ℤ, z ^ 2 < 40 → -6 ≤ z ∧ z ≤ 6 := fun z hz => by
      have : |z| < 7 := by
        by_contra h; have := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 7) (not_lt.mp h) 2
        rw [sq_abs] at this; omega
      have := abs_lt.mp this; exact ⟨by omega, by omega⟩
    have ha_l : -6 ≤ a := (b6 a (by have := sq_nonneg b; omega)).1
    have ha_u : a ≤ 6 := (b6 a (by have := sq_nonneg b; omega)).2
    have hb_l : -6 ≤ b := (b6 b (by have := sq_nonneg a; omega)).1
    have hb_u : b ≤ 6 := (b6 b (by have := sq_nonneg a; omega)).2
    have hsum : |a| + |b| ≤ 8 := by
      have ha_abs : |a| ≤ 6 := abs_le.mpr ⟨ha_l, ha_u⟩
      have hb_abs : |b| ≤ 6 := abs_le.mpr ⟨hb_l, hb_u⟩
      have hsq_ab : |a| ^ 2 + |b| ^ 2 ≤ 39 := by rw [sq_abs, sq_abs]; omega
      by_contra hgt
      have hge9 : 9 ≤ |a| + |b| := by omega
      have h0a := abs_nonneg a; have h0b := abs_nonneg b
      -- If |a| + |b| >= 9 and |a|, |b| <= 6, then |a|^2 + |b|^2 >= 25 + 16 = 41 > 39
      have hsq_ab : |a| ^ 2 + |b| ^ 2 ≤ 39 := by rw [sq_abs, sq_abs]; omega
      rcases le_or_gt |a| 4 with h4 | h4
      · have h5 := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 5) (show 5 ≤ |b| by omega) 2
        have h3 := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 3) (show 3 ≤ |a| by omega) 2
        rcases eq_or_lt_of_le (show 5 ≤ |b| by omega) with hb5 | hb6
        · have h4' := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 4) (show 4 ≤ |a| by omega) 2
          omega
        · have h6' := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 6) (show 6 ≤ |b| by omega) 2
          omega
      · have h5 := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 5) (show 5 ≤ |a| by omega) 2
        have h3 := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 3) (show 3 ≤ |b| by omega) 2
        rcases eq_or_lt_of_le (show 5 ≤ |a| by omega) with ha5 | ha6
        · have h4' := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 4) (show 4 ≤ |b| by omega) 2
          omega
        · have h6' := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 6) (show 6 ≤ |a| by omega) 2
          omega
    have h6 : (|a| + 1) ^ 2 + (|b| + 1) ^ 2 ≤ 58 := by
      have hsq_ab : |a| ^ 2 + |b| ^ 2 ≤ 39 := by rw [sq_abs, sq_abs]; omega
      rcases eq_or_lt_of_le hsq_ab with heq | hlt
      · -- 39 is not a sum of two squares mod 4
        exfalso
        have hm4 : ∀ z : ℤ, z ^ 2 % 4 = 0 ∨ z ^ 2 % 4 = 1 := fun z => by
          have : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
          rcases this with h | h | h | h <;>
            (rw [sq, Int.mul_emod, h]; omega)
        rcases hm4 |a| with h1' | h1' <;> rcases hm4 |b| with h2' | h2' <;> omega
      · rcases eq_or_lt_of_le (show |a| ^ 2 + |b| ^ 2 ≤ 38 by omega) with heq | hlt2
        · exfalso
          have hbd : ∀ u v : ℤ, 0 ≤ u → 0 ≤ v → u ^ 2 + v ^ 2 = 38 → u ≤ 6 := fun u v _ _ h => by
            by_contra h7
            have h7' : (7 : ℤ) ≤ u := by omega
            have h49 : (7 : ℤ) * 7 ≤ u * u := mul_le_mul h7' h7' (by norm_num1) (by omega)
            rw [sq] at h
            linarith only [h, h49, sq_nonneg v]
          have ha0 : 0 ≤ |a| := abs_nonneg a
          have hb0 : 0 ≤ |b| := abs_nonneg b
          have ha6 : |a| ≤ 6 := hbd |a| |b| ha0 hb0 heq
          have hb6 : |b| ≤ 6 := hbd |b| |a| hb0 ha0 (by omega)
          have hsq6 : ∀ u : ℤ, 0 ≤ u → u ≤ 6 →
              u ^ 2 = 0 ∨ u ^ 2 = 1 ∨ u ^ 2 = 4 ∨ u ^ 2 = 9 ∨
                u ^ 2 = 16 ∨ u ^ 2 = 25 ∨ u ^ 2 = 36 := fun u h0 h6 => by
            interval_cases u <;> norm_num
          have h1 := hsq6 |a| ha0 ha6
          have h2 := hsq6 |b| hb0 hb6
          omega
        · -- |a|^2 + |b|^2 <= 37; if = 37 then {|a|,|b|} = {6,1} so |a|+|b| = 7
          rcases eq_or_lt_of_le (show |a| ^ 2 + |b| ^ 2 ≤ 37 by omega) with heq | hlt3
          · have : |a| + |b| ≤ 7 := by
              by_contra h8; have : |a| + |b| = 8 := by omega
              have h64 : |a| ^ 2 + |b| ^ 2 + 2 * (|a| * |b|) = 64 := by
                linarith [show (|a| + |b|) ^ 2 = 64 by rw [this]; norm_num,
                  show (|a| + |b|) ^ 2 = |a| ^ 2 + |b| ^ 2 + 2 * (|a| * |b|) by ring]
              omega
            linarith
          · linarith
    have hga : g0.1 ^ 2 ≤ (|a| + 1) ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_nonneg (add_nonneg (abs_nonneg a) zero_le_one), abs_le]
      rcases le_total 0 a with ha0 | ha0
      · rw [abs_of_nonneg ha0]; exact ⟨by omega, by omega⟩
      · rw [abs_of_nonpos ha0]; exact ⟨by omega, by omega⟩)
    have hgb : g0.2 ^ 2 ≤ (|b| + 1) ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_nonneg (add_nonneg (abs_nonneg b) zero_le_one), abs_le]
      rcases le_total 0 b with hb0 | hb0
      · rw [abs_of_nonneg hb0]; exact ⟨by omega, by omega⟩
      · rw [abs_of_nonpos hb0]; exact ⟨by omega, by omega⟩)
    omega
  by_cases he1 : g0 = (-6, 2)
  · subst he1; rw [hq_m62] at hq; injection hq with hqq; subst hqq
    rcases idx with ⟨r, hr⟩
    interval_cases r <;>
      (change ((_ : ℤ) ^ 2 + (_ : ℤ) ^ 2) < 40 at hgn; norm_num at hgn)
  · by_cases he2 : g0 = (6, -2)
    · subst he2; rw [hq_62] at hq; injection hq with hqq; subst hqq
      rcases idx with ⟨r, hr⟩
      interval_cases r <;>
        (change ((_ : ℤ) ^ 2 + (_ : ℤ) ^ 2) < 40 at hgn; norm_num at hgn)
    · -- Any other bad g0 has L_inf >= 4 from both (-6, 2) and (6, -2)
      have hsep1 := (bad_pair_separation_core hbad0 hbad_m62 he1).1
      have hsep2 := (bad_pair_separation_core hbad0 hbad_62 he2).1
      exact not_isBad_annulus hbad0 hge40 hg0_bound hsep1 hsep2

/-! ### Section 7. Closed-Form Violating-Pair Phase-Space Density -/

private noncomputable def circPrim (R x : ℝ) : ℝ :=
  (x * Real.sqrt (R ^ 2 - x ^ 2) + R ^ 2 * Real.arcsin (x / R)) / 2

private lemma hasDerivAt_circPrim {R x : ℝ} (hR : 0 < R) (hx : |x| < R) :
    HasDerivAt (circPrim R) (Real.sqrt (R ^ 2 - x ^ 2)) x := by
  have hsub : 0 < R ^ 2 - x ^ 2 := by
    have := sq_lt_sq.mpr (by rwa [abs_of_pos hR] : |x| < |R|)
    linarith
  have hdiv_lt : |x / R| < 1 := by rwa [abs_div, abs_of_pos hR, div_lt_one hR]
  have hd_inner : HasDerivAt (fun t : ℝ => R ^ 2 - t ^ 2) (-(2 * x)) x := by
    have h := (hasDerivAt_const x (R ^ 2)).sub ((hasDerivAt_id x).pow 2)
    have heq : (0 : ℝ) - ((2 : ℕ) : ℝ) * x ^ (2 - 1) * 1 = -(2 * x) := by norm_num
    exact heq ▸ h
  have hd_sqrt0 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (R ^ 2 - x ^ 2))) (R ^ 2 - x ^ 2) := by
    set y : ℝ := R ^ 2 - x ^ 2
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hc : ContinuousAt (fun t : ℝ => Real.sqrt (y + t) + Real.sqrt y) 0 :=
      (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.add continuousAt_id)).add
        continuousAt_const
    have h0 : Real.sqrt (y + 0) + Real.sqrt y = 2 * Real.sqrt y := by rw [add_zero]; ring1
    have hne0 : Real.sqrt (y + 0) + Real.sqrt y ≠ 0 := by
      rw [h0]; exact ne_of_gt (mul_pos (by norm_num1) (Real.sqrt_pos.mpr hsub))
    have hlim : Filter.Tendsto (fun t : ℝ => 1 / (Real.sqrt (y + t) + Real.sqrt y))
        (nhds 0) (nhds (1 / (2 * Real.sqrt y))) := by
      have hi : Filter.Tendsto (fun t : ℝ => (Real.sqrt (y + t) + Real.sqrt y)⁻¹)
          (nhds 0) (nhds (Real.sqrt (y + 0) + Real.sqrt y)⁻¹) := hc.inv₀ hne0
      rw [h0] at hi
      simpa only [one_div] using hi
    have hop : IsOpen {t : ℝ | 0 < y + t} :=
      isOpen_lt continuous_const (continuous_const.add continuous_id)
    have h0m : (0 : ℝ) ∈ {t : ℝ | 0 < y + t} := by
      change 0 < y + 0; rw [add_zero]; exact hsub
    have hev : (fun t : ℝ => 1 / (Real.sqrt (y + t) + Real.sqrt y)) =ᶠ[nhdsWithin 0 {(0 : ℝ)}ᶜ]
        (fun t : ℝ => t⁻¹ • (Real.sqrt (y + t) - Real.sqrt y)) := by
      filter_upwards [nhdsWithin_le_nhds (hop.mem_nhds h0m), self_mem_nhdsWithin] with t ht hne
      have hne' : t ≠ 0 := hne
      have ht' : 0 < y + t := ht
      have hpos : 0 < Real.sqrt (y + t) + Real.sqrt y :=
        add_pos (Real.sqrt_pos.mpr ht') (Real.sqrt_pos.mpr hsub)
      have hdif : (Real.sqrt (y + t) - Real.sqrt y) * (Real.sqrt (y + t) + Real.sqrt y) = t := by
        linear_combination Real.sq_sqrt (le_of_lt ht') - Real.sq_sqrt (le_of_lt hsub)
      rw [smul_eq_mul, inv_mul_eq_div, div_eq_div_iff (ne_of_gt hpos) hne', one_mul]
      exact hdif.symm
    exact (hlim.mono_left nhdsWithin_le_nhds).congr' hev
  have hd_sqrt : HasDerivAt (fun t : ℝ => Real.sqrt (R ^ 2 - t ^ 2))
      (-(2 * x) / (2 * Real.sqrt (R ^ 2 - x ^ 2))) x := by
    have h := hd_sqrt0.comp x hd_inner
    rwa [one_div_mul_eq_div] at h
  have hd_prod : HasDerivAt (fun t : ℝ => t * Real.sqrt (R ^ 2 - t ^ 2))
      (Real.sqrt (R ^ 2 - x ^ 2) + x * (-(2 * x) / (2 * Real.sqrt (R ^ 2 - x ^ 2)))) x := by
    have h := (hasDerivAt_id x).mul hd_sqrt
    have heq : 1 * Real.sqrt (R ^ 2 - x ^ 2) +
        id x * (-(2 * x) / (2 * Real.sqrt (R ^ 2 - x ^ 2))) =
        Real.sqrt (R ^ 2 - x ^ 2) + x * (-(2 * x) / (2 * Real.sqrt (R ^ 2 - x ^ 2))) := by
      simp only [one_mul, id_eq]
    exact heq ▸ h
  have hd_div : HasDerivAt (fun t : ℝ => t / R) (1 / R) x :=
    (hasDerivAt_id x).div_const R
  have hd_asin : HasDerivAt (fun t : ℝ => Real.arcsin (t / R))
      (1 / Real.sqrt (1 - (x / R) ^ 2) * (1 / R)) x :=
    (Real.hasDerivAt_arcsin (by linarith [(abs_lt.mp hdiv_lt).1])
      (by linarith [(abs_lt.mp hdiv_lt).2])).comp x hd_div
  have hd_all : HasDerivAt (circPrim R)
      ((Real.sqrt (R ^ 2 - x ^ 2) + x * (-(2 * x) / (2 * Real.sqrt (R ^ 2 - x ^ 2))) +
        R ^ 2 * (1 / Real.sqrt (1 - (x / R) ^ 2) * (1 / R))) / 2) x :=
    (hd_prod.add (hd_asin.const_mul (R ^ 2))).div_const 2
  convert hd_all using 1
  have hsne : Real.sqrt (R ^ 2 - x ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsub)
  have h1mx : Real.sqrt (1 - (x / R) ^ 2) = Real.sqrt (R ^ 2 - x ^ 2) / R := by
    rw [show 1 - (x / R) ^ 2 = (R ^ 2 - x ^ 2) / R ^ 2 by field_simp [ne_of_gt hR],
      Real.sqrt_div (le_of_lt hsub), Real.sqrt_sq (le_of_lt hR)]
  rw [h1mx]
  have hsq : Real.sqrt (R ^ 2 - x ^ 2) ^ 2 = R ^ 2 - x ^ 2 := Real.sq_sqrt (le_of_lt hsub)
  field_simp [hsne, ne_of_gt hR]; rw [hsq]; ring1

private noncomputable def sliceFormula (b : ℝ) : ℝ :=
  let s : ℝ := Real.sqrt (1 - Real.sqrt 2 / 2)
  let c8 : ℝ := Real.cos (Real.pi / 8)
  let t1 : ℝ := (1 + Real.sqrt 2 - Real.sqrt (19 - 10 * Real.sqrt 2)) / (8 * c8)
  let t2 : ℝ := (1 + Real.sqrt 2 + Real.sqrt (19 - 10 * Real.sqrt 2)) / (8 * c8)
  let b1 : ℝ := t1 / s
  let b2 : ℝ := 1 / 2 - (c8 / Real.sqrt 2 - t2) / s
  if |b| < b1 then
    (c8 - (1 + Real.sqrt 2) * (s * |b|) - Real.sqrt (minimaxBound ^ 2 - (s * |b|) ^ 2)) / c8
  else if b2 < |b| ∧ |b| < 1 / 2 then
    ((1 + Real.sqrt 2) * (s * (|b| + 1 / Real.sqrt 2)) - c8 -
      Real.sqrt (minimaxBound ^ 2 - (s * (|b| + 1 / Real.sqrt 2)) ^ 2)) / c8
  else
    0

private lemma vol_two_intervals (l1 u1 l2 u2 : ℝ) (h1 : l1 ≤ u1) (h12 : u1 < l2) (h2 : l2 ≤ u2) :
    (MeasureTheory.volume (Set.Ioc l1 u1 ∪ Set.Ico l2 u2)).toReal = (u1 - l1) + (u2 - l2) := by
  have hdisj : Disjoint (Set.Ioc l1 u1) (Set.Ico l2 u2) :=
    Set.disjoint_left.mpr (fun _ hx hy => by linarith only [hx.2, hy.1, h12])
  rw [MeasureTheory.measure_union hdisj measurableSet_Ico, Real.volume_Ioc, Real.volume_Ico,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by linarith only [h1]), ENNReal.toReal_ofReal (by linarith only [h2])]

private lemma vol_icc_ico (l1 u1 l2 u2 : ℝ) (h1 : l1 ≤ u1) (h12 : u1 < l2) (h2 : l2 ≤ u2) :
    (MeasureTheory.volume (Set.Icc l1 u1 ∪ Set.Ico l2 u2)).toReal = (u1 - l1) + (u2 - l2) := by
  have hdisj : Disjoint (Set.Icc l1 u1) (Set.Ico l2 u2) :=
    Set.disjoint_left.mpr (fun _ hx hy => by linarith only [hx.2, hy.1, h12])
  rw [MeasureTheory.measure_union hdisj measurableSet_Ico, Real.volume_Icc, Real.volume_Ico,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by linarith only [h1]), ENNReal.toReal_ofReal (by linarith only [h2])]

private lemma badPhaseSlice_case1 {b c8 s t1 t2 b1 b2 : ℝ} {S : Set ℝ}
    (hb : -1 / 2 < b ∧ b < 1 / 2)
    (hS : S = {a : ℝ | -1 / 2 < a ∧ a < 1 / 2 ∧ minimaxBound ^ 2 ≤ phaseDistSq a b})
    (hc8 : 0 < c8)
    (hs_pos : 0 < s)
    (hratio : (1 + Real.sqrt 2) * s = c8 * Real.sqrt 2)
    (hquad : ∀ x : ℝ, x ^ 2 + (c8 - (1 + Real.sqrt 2) * x) ^ 2 - minimaxBound ^ 2 =
      (4 + 2 * Real.sqrt 2) * (x - t1) * (x - t2))
    (hb1_def : b1 = t1 / s)
    (hb2_eq : s * (b2 + 1 / Real.sqrt 2) = t2)
    (hb1_bounds : 5 / 100 < b1 ∧ b1 < 6 / 100)
    (hb2_bounds : 44 / 100 < b2 ∧ b2 < 45 / 100)
    (ht1_lt_t2 : t1 < t2)
    (ht2_lt_M : s * (1 / 2 + 1 / Real.sqrt 2) < minimaxBound)
    (phase_iff : ∀ a : ℝ, ∀ m0 : ℤ, nearInt (a - b * Real.sqrt 2) = m0 →
      (minimaxBound ^ 2 ≤ phaseDistSq a b ↔
        minimaxBound ^ 2 - (s * (b - (m0 : ℝ) / Real.sqrt 2)) ^ 2 ≤
          (c8 * (2 * a - b * Real.sqrt 2 - (m0 : ℝ))) ^ 2))
    (hcase1 : |b| < b1) :
    (MeasureTheory.volume S).toReal =
      (c8 - (1 + Real.sqrt 2) * (s * |b|) - Real.sqrt (minimaxBound ^ 2 - (s * |b|) ^ 2)) / c8 := by
  have c8_sq_lt : ∀ {u v : ℝ}, 0 ≤ v → (c8 * u) ^ 2 < (c8 * v) ^ 2 → u < v := fun hv h => by
    have h1 := sq_lt_sq.mp h
    rw [abs_mul, abs_mul, abs_of_pos hc8, abs_of_nonneg hv] at h1
    exact lt_of_abs_lt (lt_of_mul_lt_mul_left h1 (le_of_lt hc8))
  have c8_sq_le : ∀ {u v : ℝ}, 0 ≤ v → (c8 * u) ^ 2 ≤ (c8 * v) ^ 2 → u ≤ v := fun hv h => by
    have h1 := sq_le_sq.mp h
    rw [abs_mul, abs_mul, abs_of_pos hc8, abs_of_nonneg hv] at h1
    exact le_of_abs_le (le_of_mul_le_mul_left h1 hc8)
  have c8_le_sq : ∀ {u v : ℝ}, 0 ≤ u → u ≤ |v| → (c8 * u) ^ 2 ≤ (c8 * v) ^ 2 := fun hu h =>
    sq_le_sq.mpr (by
      rw [abs_mul, abs_mul, abs_of_pos hc8, abs_of_nonneg hu]
      exact mul_le_mul_of_nonneg_left h (le_of_lt hc8))
  set x : ℝ := s * |b|
  have hx_lt_t1 : x < t1 := by
    unfold x; rw [hb1_def] at hcase1; rw [mul_comm]; exact (lt_div_iff₀ hs_pos).mp hcase1
  have hx_lt_t2 : x < t2 := lt_trans hx_lt_t1 ht1_lt_t2
  have hx_lt_M : x < minimaxBound :=
    lt_trans hx_lt_t2 (lt_trans (by
      rw [← hb2_eq]
      have hb2_half : b2 < 1 / 2 := lt_trans hb2_bounds.2 (by norm_num1)
      exact mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le hb2_half le_rfl) hs_pos) ht2_lt_M)
  have hrem : 0 < minimaxBound ^ 2 - x ^ 2 :=
    sub_pos.mpr (sq_lt_sq.mpr (by
      rw [abs_of_nonneg (by unfold x; positivity), abs_of_pos minimaxBound_pos]; exact hx_lt_M))
  set w : ℝ := Real.sqrt (minimaxBound ^ 2 - x ^ 2) / c8
  have hw_pos : 0 < w := by positivity
  have hq_pos : 0 < x ^ 2 + (c8 - (1 + Real.sqrt 2) * x) ^ 2 - minimaxBound ^ 2 := by
    rw [hquad x, mul_assoc]
    exact mul_pos (by positivity) (mul_pos_of_neg_of_neg (sub_neg.mpr hx_lt_t1)
      (sub_neg.mpr hx_lt_t2))
  have hlin_pos : 0 < c8 - (1 + Real.sqrt 2) * x := by
    have hx_eq : (1 + Real.sqrt 2) * x = c8 * (|b| * Real.sqrt 2) := by
      unfold x; rw [← mul_assoc, hratio]; ring1
    rw [hx_eq]
    have hb_s : |b| * Real.sqrt 2 < 1 :=
      lt_trans (mul_lt_mul'' (lt_trans hcase1 hb1_bounds.2) sqrt_two_bounds.2 (abs_nonneg b)
        (by norm_num)) (by norm_num)
    exact sub_pos.mpr (mul_lt_of_lt_one_right hc8 hb_s)
  have hw_lt : w < 1 - |b| * Real.sqrt 2 := by
    have h1 : c8 * w = Real.sqrt (minimaxBound ^ 2 - x ^ 2) := mul_div_cancel₀ _ (ne_of_gt hc8)
    have h2 : c8 * (1 - |b| * Real.sqrt 2) = c8 - (1 + Real.sqrt 2) * x := by
      unfold x; linear_combination |b| * hratio
    have hsq : (c8 * w) ^ 2 < (c8 * (1 - |b| * Real.sqrt 2)) ^ 2 := by
      rw [h1, h2, Real.sq_sqrt (le_of_lt hrem)]
      exact lin_lt1 hq_pos 1 one_pos (le_of_eq (by ring1))
    have hpos1 : 0 < 1 - |b| * Real.sqrt 2 :=
      pos_of_mul_pos_right (by rwa [h2]) (le_of_lt hc8)
    exact c8_sq_lt (le_of_lt hpos1) hsq
  have hrhs : (c8 - (1 + Real.sqrt 2) * x - Real.sqrt (minimaxBound ^ 2 - x ^ 2)) / c8 =
      1 - |b| * Real.sqrt 2 - w := by
    have h2 : (1 + Real.sqrt 2) * x = c8 * (|b| * Real.sqrt 2) := by
      unfold x; linear_combination |b| * hratio
    unfold w; rw [h2]; field_simp [ne_of_gt hc8]
  rw [hrhs]
  clear hquad hratio hb1_def hb2_eq hb2_bounds ht1_lt_t2 ht2_lt_M hx_lt_t1 hx_lt_t2 hx_lt_M
    hq_pos hlin_pos hrhs
  have hmem0 : ∀ a : ℝ, -1 / 2 < a → a < 1 / 2 →
      (a ∈ S ↔ nearInt (a - b * Real.sqrt 2) = 0 ∧ w ≤ |2 * a - b * Real.sqrt 2|) := by
    intro a ha1 ha2
    rw [hS]
    constructor
    · intro ⟨_, _, hbad⟩
      have hbox := bad_phase_six_boxes ⟨ha1, ha2⟩ hb hbad
      have hb6 : |b| < 6 / 100 := lt_trans hcase1 hb1_bounds.2
      have hm0 : nearInt (a - b * Real.sqrt 2) = 0 := by
        rcases hbox with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
        · exact h
        · exact h
        · exact (not_lt_of_gt (lt_trans (abs_lt.mp hb6).2 (by norm_num1)) h).elim
        · exact (not_lt_of_gt (lt_trans (by norm_num1) (abs_lt.mp hb6).1) h).elim
        · exact (not_lt_of_gt (lt_trans (abs_lt.mp hb6).2 (by norm_num1)) h).elim
        · exact (not_lt_of_gt (lt_trans (by norm_num1) (abs_lt.mp hb6).1) h).elim
      refine ⟨hm0, ?_⟩
      have hp := (phase_iff a 0 hm0).mp hbad
      simp only [Int.cast_zero, zero_div, sub_zero] at hp
      have hxs : (s * b) ^ 2 = x ^ 2 := by unfold x; rw [mul_pow, mul_pow, sq_abs]
      rw [hxs] at hp
      have hcw : (c8 * w) ^ 2 ≤ (c8 * |2 * a - b * Real.sqrt 2|) ^ 2 := by
        rw [mul_div_cancel₀ _ (ne_of_gt hc8), Real.sq_sqrt (le_of_lt hrem)]
        simpa only [mul_pow, sq_abs] using hp
      exact c8_sq_le (abs_nonneg _) hcw
    · rintro ⟨hm0, hwle⟩
      refine ⟨ha1, ha2, (phase_iff a 0 hm0).mpr ?_⟩
      simp only [Int.cast_zero, zero_div, sub_zero]
      have hxs : (s * b) ^ 2 = x ^ 2 := by unfold x; rw [mul_pow, mul_pow, sq_abs]
      rw [hxs]
      have hcw : (c8 * w) ^ 2 ≤ (c8 * (2 * a - b * Real.sqrt 2)) ^ 2 :=
        c8_le_sq (le_of_lt hw_pos) hwle
      rwa [mul_div_cancel₀ _ (ne_of_gt hc8), Real.sq_sqrt (le_of_lt hrem)] at hcw
  rcases le_or_gt 0 b with hbp | hbn
  · have habs_b : |b| = b := abs_of_nonneg hbp
    rw [habs_b] at hw_lt ⊢
    rcases eq_or_lt_of_le hbp with rfl | hbp'
    · have hw1' : w < 1 := by simpa only [zero_mul, sub_zero] using hw_lt
      have hS0 : S = Set.Ioc (-1 / 2) (-w / 2) ∪ Set.Ico (w / 2) (1 / 2) := by
        ext a; simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ico]
        by_cases ha : -1 / 2 < a ∧ a < 1 / 2
        · rw [hmem0 a ha.1 ha.2, nearInt_eq_iff]; simp only [zero_mul, sub_zero, Int.cast_zero]
          refine ⟨fun ⟨_, hw1⟩ => ?_, ?_⟩
          · rcases le_or_gt a 0 with hn | hp
            · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos zero_le_two hn)] at hw1
              exact Or.inl ⟨ha.1, lin_le1 hw1 (1 / 2) (by norm_num1) (le_of_eq (by ring1))⟩
            · rw [abs_of_pos (mul_pos two_pos hp)] at hw1
              exact Or.inr ⟨lin_le1 hw1 (1 / 2) (by norm_num1) (le_of_eq (by ring1)), ha.2⟩
          · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
            · refine ⟨⟨ha.1.le, ha.2⟩, ?_⟩
              rw [abs_of_neg (lin_lt2 hw_pos h2 1 2 one_pos zero_le_two (le_of_eq (by ring1)))]
              exact lin_le1 h2 2 zero_le_two (le_of_eq (by ring1))
            · refine ⟨⟨ha.1.le, ha.2⟩, ?_⟩
              rw [abs_of_pos (lin_lt2 hw_pos h1 1 2 one_pos zero_le_two (le_of_eq (by ring1)))]
              exact lin_le1 h1 2 zero_le_two (le_of_eq (by ring1))
        · refine ⟨by rw [hS]; exact fun h => (ha ⟨h.1, h.2.1⟩).elim, ?_⟩
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact (ha ⟨h1, lin_lt2 hw_pos h2 (1 / 2) 1 (by norm_num1) zero_le_one
              (eq_nn (1 / 2) (by norm_num1) (by ring1))⟩).elim
          · exact (ha ⟨lin_lt2 hw_pos h1 (1 / 2) 1 (by norm_num1) zero_le_one
              (eq_nn (1 / 2) (by norm_num1) (by ring1)), h2⟩).elim
      rw [hS0, vol_two_intervals _ _ _ _
        (lin_le1 hw1'.le (1 / 2) (by norm_num1) (le_of_eq (by ring1)))
        (lin_lt1 hw_pos 1 one_pos (le_of_eq (by ring1)))
        (lin_le1 hw1'.le (1 / 2) (by norm_num1) (le_of_eq (by ring1)))]
      ring1
    · have hbsp : 0 < b * Real.sqrt 2 := mul_pos hbp' sqrt_two_pos
      have hS_pos : S = Set.Icc (b * Real.sqrt 2 - 1 / 2) ((b * Real.sqrt 2 - w) / 2) ∪
          Set.Ico ((b * Real.sqrt 2 + w) / 2) (1 / 2) := by
        ext a; simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ico]
        by_cases ha : -1 / 2 < a ∧ a < 1 / 2
        · rw [hmem0 a ha.1 ha.2, nearInt_eq_iff, Int.cast_zero, sub_zero]
          refine ⟨fun ⟨⟨h1, _⟩, hw1⟩ => ?_, ?_⟩
          · rcases le_or_gt (2 * a - b * Real.sqrt 2) 0 with hn | hp
            · rw [abs_of_nonpos hn] at hw1
              exact Or.inl ⟨lin_le1 h1 1 zero_le_one (le_of_eq (by ring1)),
                lin_le1 hw1 (1 / 2) (by norm_num1) (le_of_eq (by ring1))⟩
            · rw [abs_of_pos hp] at hw1
              exact Or.inr ⟨lin_le1 hw1 (1 / 2) (by norm_num1) (le_of_eq (by ring1)), ha.2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
            · refine ⟨⟨lin_le1 h1 1 zero_le_one (le_of_eq (by ring1)),
                lin_lt3 hw_pos hbsp.le h2 (1 / 2) (1 / 2) 1 (by norm_num1) (by norm_num1)
                  zero_le_one (eq_nn (1 / 2) (by norm_num1) (by ring1))⟩, ?_⟩
              rw [abs_of_neg (lin_lt2 hw_pos h2 1 2 one_pos zero_le_two (le_of_eq (by ring1)))]
              exact lin_le1 h2 2 zero_le_two (le_of_eq (by ring1))
            · refine ⟨⟨(lin_lt3 hw_pos hw_lt.le h1 1 (1 / 2) 1 one_pos (by norm_num1) zero_le_one
                (le_of_eq (by ring1))).le,
                lin_lt2 ha.2 hbsp.le 1 1 one_pos zero_le_one (le_of_eq (by ring1))⟩, ?_⟩
              rw [abs_of_pos (lin_lt2 hw_pos h1 1 2 one_pos zero_le_two (le_of_eq (by ring1)))]
              exact lin_le1 h1 2 zero_le_two (le_of_eq (by ring1))
        · refine ⟨by rw [hS]; exact fun h => (ha ⟨h.1, h.2.1⟩).elim, ?_⟩
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact (ha ⟨lin_lt2 hbsp h1 1 1 one_pos zero_le_one (le_of_eq (by ring1)),
              lin_lt3 hw_pos hw_lt.le h2 1 (1 / 2) 1 one_pos (by norm_num1) zero_le_one
                (le_of_eq (by ring1))⟩).elim
          · exact (ha ⟨lin_lt3 hbsp hw_pos.le h1 (1 / 2) (1 / 2) 1 (by norm_num1) (by norm_num1)
              zero_le_one (eq_nn (1 / 2) (by norm_num1) (by ring1)), h2⟩).elim
      rw [hS_pos, vol_icc_ico _ _ _ _
        (lin_le1 hw_lt.le (1 / 2) (by norm_num1) (le_of_eq (by ring1)))
        (lin_lt1 hw_pos 1 one_pos (le_of_eq (by ring1)))
        (lin_le1 hw_lt.le (1 / 2) (by norm_num1) (le_of_eq (by ring1)))]
      ring1
  · have habs_b : |b| = -b := abs_of_neg hbn
    rw [habs_b] at hw_lt ⊢
    have hw_lt' : w < 1 + b * Real.sqrt 2 := lin_lt1 hw_lt 1 one_pos (le_of_eq (by ring1))
    have hbsn : b * Real.sqrt 2 < 0 := mul_neg_of_neg_of_pos hbn sqrt_two_pos
    have hS_neg : S = Set.Ioc (-1 / 2) ((b * Real.sqrt 2 - w) / 2) ∪
        Set.Ico ((b * Real.sqrt 2 + w) / 2) (b * Real.sqrt 2 + 1 / 2) := by
      ext a; simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ico]
      by_cases ha : -1 / 2 < a ∧ a < 1 / 2
      · rw [hmem0 a ha.1 ha.2, nearInt_eq_iff, Int.cast_zero, sub_zero]
        refine ⟨fun ⟨⟨_, h2⟩, hw1⟩ => ?_, ?_⟩
        · rcases le_or_gt (2 * a - b * Real.sqrt 2) 0 with hn | hp
          · rw [abs_of_nonpos hn] at hw1
            exact Or.inl ⟨ha.1, lin_le1 hw1 (1 / 2) (by norm_num1) (le_of_eq (by ring1))⟩
          · rw [abs_of_pos hp] at hw1
            exact Or.inr ⟨lin_le1 hw1 (1 / 2) (by norm_num1) (le_of_eq (by ring1)),
              lin_lt1 h2 1 one_pos (le_of_eq (by ring1))⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · refine ⟨⟨lin_le2 h1.le hbsn.le 1 1 zero_le_one zero_le_one (le_of_eq (by ring1)),
              lin_lt3 hw_pos hw_lt'.le h2 1 (1 / 2) 1 one_pos (by norm_num1) zero_le_one
                (le_of_eq (by ring1))⟩, ?_⟩
            rw [abs_of_neg (lin_lt2 hw_pos h2 1 2 one_pos zero_le_two (le_of_eq (by ring1)))]
            exact lin_le1 h2 2 zero_le_two (le_of_eq (by ring1))
          · refine ⟨⟨(lin_lt3 hw_pos hbsn.le h1 (1 / 2) (1 / 2) 1 (by norm_num1) (by norm_num1)
                zero_le_one (eq_nn (1 / 2) (by norm_num1) (by ring1))).le,
              lin_lt1 h2 1 one_pos (le_of_eq (by ring1))⟩, ?_⟩
            rw [abs_of_pos (lin_lt2 hw_pos h1 1 2 one_pos zero_le_two (le_of_eq (by ring1)))]
            exact lin_le1 h1 2 zero_le_two (le_of_eq (by ring1))
      · refine ⟨by rw [hS]; exact fun h => (ha ⟨h.1, h.2.1⟩).elim, ?_⟩
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact (ha ⟨h1, lin_lt3 hw_pos hbsn.le h2 (1 / 2) (1 / 2) 1 (by norm_num1) (by norm_num1)
            zero_le_one (eq_nn (1 / 2) (by norm_num1) (by ring1))⟩).elim
        · exact (ha ⟨lin_lt3 hw_pos hw_lt'.le h1 1 (1 / 2) 1 one_pos (by norm_num1) zero_le_one
            (le_of_eq (by ring1)),
            lin_lt2 h2 hbsn.le 1 1 one_pos zero_le_one (le_of_eq (by ring1))⟩).elim
    rw [hS_neg, vol_two_intervals _ _ _ _
      (lin_le1 hw_lt'.le (1 / 2) (by norm_num1) (le_of_eq (by ring1)))
      (lin_lt1 hw_pos 1 one_pos (le_of_eq (by ring1)))
      (lin_le1 hw_lt'.le (1 / 2) (by norm_num1) (le_of_eq (by ring1)))]
    ring1

private lemma badPhaseSlice_case2 {b c8 s t1 t2 b2 : ℝ} {S : Set ℝ}
    (hb : -1 / 2 < b ∧ b < 1 / 2)
    (hS : S = {a : ℝ | -1 / 2 < a ∧ a < 1 / 2 ∧ minimaxBound ^ 2 ≤ phaseDistSq a b})
    (hc8 : 0 < c8) (hc8_sq : c8 ^ 2 = (2 + Real.sqrt 2) / 4)
    (hs_pos : 0 < s) (hs_shift : s * (1 / 2 + 1 / Real.sqrt 2) = c8 / Real.sqrt 2)
    (ht1_lt_t2 : t1 < t2)
    (hratio : (1 + Real.sqrt 2) * s = c8 * Real.sqrt 2)
    (hquad : ∀ x : ℝ, x ^ 2 + (c8 - (1 + Real.sqrt 2) * x) ^ 2 - minimaxBound ^ 2 =
      (4 + 2 * Real.sqrt 2) * (x - t1) * (x - t2))
    (hb2_eq : s * (b2 + 1 / Real.sqrt 2) = t2)
    (hb2_bounds : 44 / 100 < b2 ∧ b2 < 45 / 100)
    (ht2_lt_M : s * (1 / 2 + 1 / Real.sqrt 2) < minimaxBound)
    (phase_iff : ∀ a : ℝ, ∀ m0 : ℤ, nearInt (a - b * Real.sqrt 2) = m0 →
      (minimaxBound ^ 2 ≤ phaseDistSq a b ↔
        minimaxBound ^ 2 - (s * (b - (m0 : ℝ) / Real.sqrt 2)) ^ 2 ≤
          (c8 * (2 * a - b * Real.sqrt 2 - (m0 : ℝ))) ^ 2))
    (hcase2 : b2 < |b| ∧ |b| < 1 / 2) :
    (MeasureTheory.volume S).toReal =
      ((1 + Real.sqrt 2) * (s * (|b| + 1 / Real.sqrt 2)) - c8 -
        Real.sqrt (minimaxBound ^ 2 - (s * (|b| + 1 / Real.sqrt 2)) ^ 2)) / c8 := by
  have c8_sq_lt : ∀ {u v : ℝ}, 0 ≤ v → (c8 * u) ^ 2 < (c8 * v) ^ 2 → u < v := fun hv h => by
    have h1 := sq_lt_sq.mp h
    rw [abs_mul, abs_mul, abs_of_pos hc8, abs_of_nonneg hv] at h1
    exact lt_of_abs_lt (lt_of_mul_lt_mul_left h1 (le_of_lt hc8))
  have c8_sq_le : ∀ {u v : ℝ}, 0 ≤ v → (c8 * u) ^ 2 ≤ (c8 * v) ^ 2 → u ≤ v := fun hv h => by
    have h1 := sq_le_sq.mp h
    rw [abs_mul, abs_mul, abs_of_pos hc8, abs_of_nonneg hv] at h1
    exact le_of_abs_le (le_of_mul_le_mul_left h1 hc8)
  have c8_le_sq : ∀ {u v : ℝ}, 0 ≤ u → u ≤ |v| → (c8 * u) ^ 2 ≤ (c8 * v) ^ 2 := fun hu h =>
    sq_le_sq.mpr (by
      rw [abs_mul, abs_mul, abs_of_pos hc8, abs_of_nonneg hu]
      exact mul_le_mul_of_nonneg_left h (le_of_lt hc8))
  have hbs_lt1 : -(1 : ℝ) < b * Real.sqrt 2 ∧ b * Real.sqrt 2 < 1 :=
    ⟨lin_lt2 (mul_lt_mul_of_pos_right hb.1 sqrt_two_pos) sqrt_two_bounds.2.le 1 (1 / 2)
        one_pos (by norm_num1) (eq_nn (732233 / 2500000) (by norm_num1) (by ring1)),
     lin_lt2 (mul_lt_mul_of_pos_right hb.2 sqrt_two_pos) sqrt_two_bounds.2.le 1 (1 / 2)
        one_pos (by norm_num1) (eq_nn (732233 / 2500000) (by norm_num1) (by ring1))⟩
  set x : ℝ := s * (|b| + 1 / Real.sqrt 2)
  have hsq2 := sq_sqrt_two
  have hx_gt_t2 : t2 < x := by
    rw [← hb2_eq]
    exact mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le hcase2.1 le_rfl) hs_pos
  have hx_lt_X0 : x < s * (1 / 2 + 1 / Real.sqrt 2) :=
    mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le hcase2.2 le_rfl) hs_pos
  have hx_nonneg : 0 ≤ x := le_of_lt (mul_pos hs_pos (by positivity))
  have hx_lt_M : x < minimaxBound := lt_trans hx_lt_X0 ht2_lt_M
  have hrem : 0 < minimaxBound ^ 2 - x ^ 2 :=
    sub_pos.mpr (pow_lt_pow_left₀ hx_lt_M hx_nonneg (by norm_num1))
  set w : ℝ := Real.sqrt (minimaxBound ^ 2 - x ^ 2) / c8
  have hw_pos : 0 < w := by positivity
  have hq_pos : 0 < x ^ 2 + (c8 - (1 + Real.sqrt 2) * x) ^ 2 - minimaxBound ^ 2 := by
    rw [hquad x]
    exact mul_pos (mul_pos (by positivity) (sub_pos.mpr (lt_trans ht1_lt_t2 hx_gt_t2)))
      (sub_pos.mpr hx_gt_t2)
  have hlin_eq : (1 + Real.sqrt 2) * x - c8 = c8 * (|b| * Real.sqrt 2) := by
    unfold x
    have h1 : (1 + Real.sqrt 2) * (s * (|b| + 1 / Real.sqrt 2)) =
        (1 + Real.sqrt 2) * s * (|b| + 1 / Real.sqrt 2) := by ring1
    rw [h1, hratio]
    have : Real.sqrt 2 * (1 / Real.sqrt 2) = 1 := mul_one_div_cancel sqrt_two_ne_zero
    linear_combination c8 * this
  have hw_lt : w < |b| * Real.sqrt 2 := by
    have h1 : c8 * w = Real.sqrt (minimaxBound ^ 2 - x ^ 2) :=
      mul_div_cancel₀ _ (ne_of_gt hc8)
    have hsq : (c8 * w) ^ 2 < (c8 * (|b| * Real.sqrt 2)) ^ 2 := by
      rw [h1, ← hlin_eq, Real.sq_sqrt (le_of_lt hrem)]
      exact lin_lt1 hq_pos 1 one_pos (le_of_eq (by ring1))
    exact c8_sq_lt (by positivity) hsq
  have hrhs : ((1 + Real.sqrt 2) * x - c8 - Real.sqrt (minimaxBound ^ 2 - x ^ 2)) / c8 =
      |b| * Real.sqrt 2 - w := by
    rw [hlin_eq]; unfold w; field_simp [ne_of_gt hc8]
  rw [hrhs]
  have hw_lo : 1 / 2 < w := by
    have h1 : (c8 * (1 / 2)) ^ 2 < minimaxBound ^ 2 - x ^ 2 := by
      have hx2 : x ^ 2 < (c8 / Real.sqrt 2) ^ 2 := by
        rw [← hs_shift]; exact pow_lt_pow_left₀ hx_lt_X0 hx_nonneg (by norm_num1)
      rw [div_pow, hc8_sq, hsq2] at hx2
      rw [minimaxBound_sq, mul_pow, hc8_sq]
      exact lin_lt2 hx2 sqrt_two_bounds.2.le 1 (23 / 16) one_pos (by norm_num1)
        (eq_nn (1841359 / 20000000) (by norm_num1) (by ring1))
    have h2 : c8 * w = Real.sqrt (minimaxBound ^ 2 - x ^ 2) :=
      mul_div_cancel₀ _ (ne_of_gt hc8)
    have h3 : (c8 * (1 / 2)) ^ 2 < (c8 * w) ^ 2 := by
      rwa [h2, Real.sq_sqrt (le_of_lt hrem)]
    exact c8_sq_lt (le_of_lt hw_pos) h3
  have hb44 : 44 / 100 < |b| := lt_trans hb2_bounds.1 hcase2.1
  rcases le_or_gt 0 b with hbp | hbn
  · have habs_b : |b| = b := abs_of_nonneg hbp
    rw [habs_b] at hw_lt hb44 ⊢
    clear hquad hratio hc8_sq hs_shift hb2_eq ht1_lt_t2 ht2_lt_M hx_gt_t2 hx_lt_X0
      hx_lt_M hq_pos hlin_eq hrhs hcase2 hb2_bounds
    have hS_pos : S = Set.Ioc (-1 / 2) ((b * Real.sqrt 2 - 1 - w) / 2) ∪
        Set.Ico ((b * Real.sqrt 2 - 1 + w) / 2) (b * Real.sqrt 2 - 1 / 2) := by
      ext a; simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ico]
      by_cases ha : -1 / 2 < a ∧ a < 1 / 2
      · rw [hS]; constructor
        · intro ⟨_, _, hbad⟩
          have hbox := bad_phase_six_boxes ⟨ha.1, ha.2⟩ hb hbad
          have hm : nearInt (a - b * Real.sqrt 2) = -1 := by
            rcases hbox with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨h, _⟩ | ⟨_, _, h⟩ |
                ⟨h, _⟩ | ⟨_, _, _, h⟩
            all_goals first
              | exact h
              | exact (not_lt_of_gt (lt_trans (by norm_num1) hb44) h).elim
          have hp := (phase_iff a (-1) hm).mp hbad
          simp only [Int.cast_neg, Int.cast_one, neg_div, sub_neg_eq_add] at hp
          have hxs : s * (b + 1 / Real.sqrt 2) = x := by unfold x; rw [habs_b]
          rw [hxs] at hp
          have hcw : w ≤ |2 * a - b * Real.sqrt 2 + 1| :=
            c8_sq_le (abs_nonneg _) (by
              rw [mul_div_cancel₀ _ (ne_of_gt hc8), Real.sq_sqrt (le_of_lt hrem),
                mul_pow c8, sq_abs, ← mul_pow]; exact hp)
          have hlt1 := (nearInt_eq_iff.mp hm).2
          simp only [Int.cast_neg, Int.cast_one] at hlt1
          rcases le_or_gt (2 * a - b * Real.sqrt 2 + 1) 0 with hn | hp'
          · rw [abs_of_nonpos hn] at hcw
            exact Or.inl ⟨ha.1, lin_le1 hcw (1 / 2) (by norm_num1) (le_of_eq (by ring1))⟩
          · rw [abs_of_pos hp'] at hcw
            exact Or.inr ⟨lin_le1 hcw (1 / 2) (by norm_num1) (le_of_eq (by ring1)),
              lin_lt1 hlt1 1 one_pos (le_of_eq (by ring1))⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · have hm : nearInt (a - b * Real.sqrt 2) = -1 := by
              rw [nearInt_eq_iff]; push_cast
              exact ⟨lin_le2 h1.le hbs_lt1.2.le 1 1 zero_le_one zero_le_one (le_of_eq (by ring1)),
                lin_lt3 hw_pos hw_lt.le h2 1 (1 / 2) 1 one_pos (by norm_num1) zero_le_one
                  (le_of_eq (by ring1))⟩
            refine ⟨ha.1, ha.2, (phase_iff a (-1) hm).mpr ?_⟩
            simp only [Int.cast_neg, Int.cast_one, neg_div, sub_neg_eq_add]
            have hxs : s * (b + 1 / Real.sqrt 2) = x := by unfold x; rw [habs_b]
            rw [hxs]
            have : (c8 * w) ^ 2 ≤ (c8 * (2 * a - b * Real.sqrt 2 + 1)) ^ 2 :=
              c8_le_sq hw_pos.le (le_abs.mpr (Or.inr
                (lin_le1 h2 2 zero_le_two (le_of_eq (by ring1)))))
            rwa [mul_div_cancel₀ _ (ne_of_gt hc8), Real.sq_sqrt (le_of_lt hrem)] at this
          · have hm : nearInt (a - b * Real.sqrt 2) = -1 := by
              rw [nearInt_eq_iff]; push_cast
              exact ⟨(lin_lt3 hw_pos hbs_lt1.2.le h1 (1 / 2) (1 / 2) 1 (by norm_num1) (by norm_num1)
                  zero_le_one (eq_nn (1 / 2) (by norm_num1) (by ring1))).le,
                lin_lt1 h2 1 one_pos (le_of_eq (by ring1))⟩
            refine ⟨ha.1, ha.2, (phase_iff a (-1) hm).mpr ?_⟩
            simp only [Int.cast_neg, Int.cast_one, neg_div, sub_neg_eq_add]
            have hxs : s * (b + 1 / Real.sqrt 2) = x := by unfold x; rw [habs_b]
            rw [hxs]
            have : (c8 * w) ^ 2 ≤ (c8 * (2 * a - b * Real.sqrt 2 + 1)) ^ 2 :=
              c8_le_sq hw_pos.le (le_abs.mpr (Or.inl
                (lin_le1 h1 2 zero_le_two (le_of_eq (by ring1)))))
            rwa [mul_div_cancel₀ _ (ne_of_gt hc8), Real.sq_sqrt (le_of_lt hrem)] at this
      · refine ⟨by rw [hS]; exact fun h => (ha ⟨h.1, h.2.1⟩).elim, ?_⟩
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> apply False.elim <;> apply ha
        · exact ⟨h1, lin_lt3 hw_lo hbs_lt1.2.le h2 (1 / 2) (1 / 2) 1 (by norm_num1) (by norm_num1)
            zero_le_one (eq_nn (3 / 4) (by norm_num1) (by ring1))⟩
        · exact ⟨lin_lt3 hw_lo hw_lt.le h1 1 (1 / 2) 1 one_pos (by norm_num1) zero_le_one
            (eq_nn (1 / 2) (by norm_num1) (by ring1)),
            lin_lt2 h2 hbs_lt1.2.le 1 1 one_pos zero_le_one (le_of_eq (by ring1))⟩
    rw [hS_pos, vol_two_intervals _ _ _ _
      (lin_le1 hw_lt.le (1 / 2) (by norm_num1) (le_of_eq (by ring1)))
      (lin_lt1 hw_pos 1 one_pos (le_of_eq (by ring1)))
      (lin_le1 hw_lt.le (1 / 2) (by norm_num1) (le_of_eq (by ring1)))]
    ring1
  · have habs_b : |b| = -b := abs_of_neg hbn
    rw [habs_b] at hw_lt hb44 ⊢
    clear hquad hratio hc8_sq hs_shift hb2_eq ht1_lt_t2 ht2_lt_M hx_gt_t2 hx_lt_X0
      hx_lt_M hq_pos hlin_eq hrhs hcase2 hb2_bounds
    have hS_neg : S = Set.Icc (b * Real.sqrt 2 + 1 / 2) ((b * Real.sqrt 2 + 1 - w) / 2) ∪
        Set.Ico ((b * Real.sqrt 2 + 1 + w) / 2) (1 / 2) := by
      ext a; simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ico]
      by_cases ha : -1 / 2 < a ∧ a < 1 / 2
      · rw [hS]; constructor
        · intro ⟨_, _, hbad⟩
          have hbox := bad_phase_six_boxes ⟨ha.1, ha.2⟩ hb hbad
          have hm : nearInt (a - b * Real.sqrt 2) = 1 := by
            rcases hbox with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h⟩ | ⟨h, _⟩ |
                ⟨_, _, _, h⟩ | ⟨h, _⟩
            all_goals first
              | exact h
              | exact (not_lt_of_gt (lin_lt1 hb44 1 one_pos (by ring_nf; norm_num)) h).elim
          have hp := (phase_iff a 1 hm).mp hbad
          simp only [Int.cast_one] at hp
          have hxs : (s * (b - 1 / Real.sqrt 2)) ^ 2 = x ^ 2 := by
            unfold x; rw [habs_b]; ring1
          rw [hxs] at hp
          have hcw : w ≤ |2 * a - b * Real.sqrt 2 - 1| :=
            c8_sq_le (abs_nonneg _) (by
              rw [mul_div_cancel₀ _ (ne_of_gt hc8), Real.sq_sqrt (le_of_lt hrem),
                mul_pow c8, sq_abs, ← mul_pow]; exact hp)
          have hle1 := (nearInt_eq_iff.mp hm).1
          simp only [Int.cast_one] at hle1
          rcases le_or_gt (2 * a - b * Real.sqrt 2 - 1) 0 with hn | hp'
          · rw [abs_of_nonpos hn] at hcw
            exact Or.inl ⟨lin_le1 hle1 1 zero_le_one (le_of_eq (by ring1)),
              lin_le1 hcw (1 / 2) (by norm_num1) (le_of_eq (by ring1))⟩
          · rw [abs_of_pos hp'] at hcw
            exact Or.inr ⟨lin_le1 hcw (1 / 2) (by norm_num1) (le_of_eq (by ring1)), ha.2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · have hm : nearInt (a - b * Real.sqrt 2) = 1 := by
              rw [nearInt_eq_iff]; push_cast
              exact ⟨lin_le1 h1 1 zero_le_one (le_of_eq (by ring1)),
                lin_lt3 hw_pos hbs_lt1.1.le h2 (1 / 2) (1 / 2) 1 (by norm_num1) (by norm_num1)
                  zero_le_one (eq_nn (1 / 2) (by norm_num1) (by ring1))⟩
            refine ⟨ha.1, ha.2, (phase_iff a 1 hm).mpr ?_⟩
            simp only [Int.cast_one]
            have hxs : (s * (b - 1 / Real.sqrt 2)) ^ 2 = x ^ 2 := by
              unfold x; rw [habs_b]; ring1
            rw [hxs]
            have : (c8 * w) ^ 2 ≤ (c8 * (2 * a - b * Real.sqrt 2 - 1)) ^ 2 :=
              c8_le_sq hw_pos.le (le_abs.mpr (Or.inr
                (lin_le1 h2 2 zero_le_two (le_of_eq (by ring1)))))
            rwa [mul_div_cancel₀ _ (ne_of_gt hc8), Real.sq_sqrt (le_of_lt hrem)] at this
          · have hm : nearInt (a - b * Real.sqrt 2) = 1 := by
              rw [nearInt_eq_iff]; push_cast
              exact ⟨(lin_lt3 hw_pos hw_lt.le h1 1 (1 / 2) 1 one_pos (by norm_num1) zero_le_one
                  (le_of_eq (by ring1))).le,
                lin_lt2 h2 hbs_lt1.1.le 1 1 one_pos zero_le_one (le_of_eq (by ring1))⟩
            refine ⟨ha.1, ha.2, (phase_iff a 1 hm).mpr ?_⟩
            simp only [Int.cast_one]
            have hxs : (s * (b - 1 / Real.sqrt 2)) ^ 2 = x ^ 2 := by
              unfold x; rw [habs_b]; ring1
            rw [hxs]
            have : (c8 * w) ^ 2 ≤ (c8 * (2 * a - b * Real.sqrt 2 - 1)) ^ 2 :=
              c8_le_sq hw_pos.le (le_abs.mpr (Or.inl
                (lin_le1 h1 2 zero_le_two (le_of_eq (by ring1)))))
            rwa [mul_div_cancel₀ _ (ne_of_gt hc8), Real.sq_sqrt (le_of_lt hrem)] at this
      · refine ⟨by rw [hS]; exact fun h => (ha ⟨h.1, h.2.1⟩).elim, ?_⟩
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> apply False.elim <;> apply ha
        · exact ⟨lin_lt2 hbs_lt1.1 h1 1 1 one_pos zero_le_one (le_of_eq (by ring1)),
            lin_lt3 hw_lo hw_lt.le h2 1 (1 / 2) 1 one_pos (by norm_num1) zero_le_one
              (eq_nn (1 / 2) (by norm_num1) (by ring1))⟩
        · exact ⟨lin_lt3 hw_lo hbs_lt1.1.le h1 (1 / 2) (1 / 2) 1 (by norm_num1) (by norm_num1)
            zero_le_one (eq_nn (3 / 4) (by norm_num1) (by ring1)), h2⟩
    rw [hS_neg, vol_icc_ico _ _ _ _
      (lin_le1 hw_lt.le (1 / 2) (by norm_num1) (le_of_eq (by ring1)))
      (lin_lt1 hw_pos 1 one_pos (le_of_eq (by ring1)))
      (lin_le1 hw_lt.le (1 / 2) (by norm_num1) (le_of_eq (by ring1)))]
    ring1

private lemma badPhaseSlice_case3 {b c8 s t1 t2 b1 b2 : ℝ} {S : Set ℝ}
    (hb : -1 / 2 < b ∧ b < 1 / 2)
    (hS : S = {a : ℝ | -1 / 2 < a ∧ a < 1 / 2 ∧ minimaxBound ^ 2 ≤ phaseDistSq a b})
    (hc8 : 0 < c8)
    (hs_pos : 0 < s)
    (hratio : (1 + Real.sqrt 2) * s = c8 * Real.sqrt 2)
    (hquad : ∀ x : ℝ, x ^ 2 + (c8 - (1 + Real.sqrt 2) * x) ^ 2 - minimaxBound ^ 2 =
      (4 + 2 * Real.sqrt 2) * (x - t1) * (x - t2))
    (hb1_def : b1 = t1 / s)
    (hb2_eq : s * (b2 + 1 / Real.sqrt 2) = t2)
    (phase_iff : ∀ a : ℝ, ∀ m0 : ℤ, nearInt (a - b * Real.sqrt 2) = m0 →
      (minimaxBound ^ 2 ≤ phaseDistSq a b ↔
        minimaxBound ^ 2 - (s * (b - (m0 : ℝ) / Real.sqrt 2)) ^ 2 ≤
          (c8 * (2 * a - b * Real.sqrt 2 - (m0 : ℝ))) ^ 2))
    (hcase1 : ¬ |b| < b1) (hcase2 : ¬ (b2 < |b| ∧ |b| < 1 / 2)) :
    (MeasureTheory.volume S).toReal =
      0 := by
  have c8_lt_sq : ∀ {u v : ℝ}, |u| < v → (c8 * u) ^ 2 < (c8 * v) ^ 2 := fun h =>
    sq_lt_sq.mpr (by
      rw [abs_mul, abs_mul, abs_of_pos hc8, abs_of_pos (lt_of_le_of_lt (abs_nonneg _) h)]
      exact mul_lt_mul_of_pos_left h hc8)
  have habs_lt : |b| < 1 / 2 := abs_lt.mpr ⟨by simpa only [neg_div] using hb.1, hb.2⟩
  have hmid : b1 ≤ |b| ∧ |b| ≤ b2 :=
    ⟨not_lt.mp hcase1, by by_contra h; exact hcase2 ⟨not_le.mp h, habs_lt⟩⟩
  have hS_sub : S ⊆ {b * Real.sqrt 2 - 1 / 2} ∪ {b * Real.sqrt 2 + 1 / 2} := by
    rw [hS]; rintro a ⟨ha1, ha2, hbad⟩
    by_contra hne
    simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at hne
    have hbox := bad_phase_six_boxes ⟨ha1, ha2⟩ hb hbad
    set m0 : ℤ := nearInt (a - b * Real.sqrt 2)
    have hgle := nearInt_le (a - b * Real.sqrt 2)
    have hglt := nearInt_lt (a - b * Real.sqrt 2)
    have hp := (phase_iff a m0 rfl).mp hbad
    have hm0_kill : m0 = 0 → False := fun hm => by
      have hm' : nearInt (a - b * Real.sqrt 2) = 0 := hm
      rw [hm] at hp; rw [hm'] at hgle hglt; simp only [Int.cast_zero, zero_div, sub_zero] at *
      set x : ℝ := s * |b|
      have hxs : (s * b) ^ 2 = x ^ 2 := by unfold x; rw [mul_pow, mul_pow, sq_abs]
      have hy : |2 * a - b * Real.sqrt 2| < 1 - |b| * Real.sqrt 2 := by
        rw [abs_lt]
        rcases le_or_gt 0 b with hbp | hbn
        · rw [abs_of_nonneg hbp]
          have hgs : -1 / 2 < a - b * Real.sqrt 2 :=
            lt_of_le_of_ne hgle (fun h => hne.1 (by linarith only [h]))
          exact ⟨lin_lt1 hgs 2 two_pos (le_of_eq (by ring1)),
            lin_lt1 ha2 2 two_pos (le_of_eq (by ring1))⟩
        · rw [abs_of_neg hbn]
          exact ⟨lin_lt1 ha1 2 two_pos (le_of_eq (by ring1)),
            lin_lt1 hglt 2 two_pos (le_of_eq (by ring1))⟩
      have hcy : (c8 * (2 * a - b * Real.sqrt 2)) ^ 2 < (c8 - (1 + Real.sqrt 2) * x) ^ 2 := by
        have h2 : c8 * (1 - |b| * Real.sqrt 2) = c8 - (1 + Real.sqrt 2) * x := by
          unfold x; linear_combination |b| * hratio
        rw [← h2]; exact c8_lt_sq hy
      have hq_le : x ^ 2 + (c8 - (1 + Real.sqrt 2) * x) ^ 2 - minimaxBound ^ 2 ≤ 0 := by
        rw [hquad x, mul_assoc]
        have h1 : 0 ≤ x - t1 := by
          unfold x; have hm1 := hmid.1; rw [hb1_def] at hm1
          rw [mul_comm]; exact sub_nonneg.mpr ((div_le_iff₀ hs_pos).mp hm1)
        have h2 : x - t2 ≤ 0 := sub_nonpos.mpr (by
          rw [← hb2_eq]
          exact (mul_lt_mul_of_pos_left
            (lt_of_le_of_lt hmid.2 (lt_add_of_pos_right b2 (by positivity))) hs_pos).le)
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (mul_nonpos_of_nonneg_of_nonpos h1 h2)
      rw [hxs] at hp
      exact not_lt_of_ge hp (lin_lt2 hcy hq_le 1 1 one_pos zero_le_one (le_of_eq (by ring1)))
    have hm1_kill : (m0 = -1 ∧ 0 < b) ∨ (m0 = 1 ∧ b < 0) → False := fun hmb => by
      set x : ℝ := s * (|b| + 1 / Real.sqrt 2)
      have hq_le : x ^ 2 + (c8 - (1 + Real.sqrt 2) * x) ^ 2 - minimaxBound ^ 2 ≤ 0 := by
        rw [hquad x, mul_assoc]
        have h2 : x - t2 ≤ 0 := sub_nonpos.mpr (by
          rw [← hb2_eq]; exact mul_le_mul_of_nonneg_left (add_le_add hmid.2 le_rfl) hs_pos.le)
        have h1 : 0 ≤ x - t1 := sub_nonneg.mpr (by
          have hlt : b1 < |b| + 1 / Real.sqrt 2 :=
            lt_of_le_of_lt hmid.1 (lt_add_of_pos_right |b| (by positivity))
          have hm' : s * b1 < x := mul_lt_mul_of_pos_left hlt hs_pos
          rw [hb1_def, mul_div_cancel₀ t1 (ne_of_gt hs_pos)] at hm'
          exact hm'.le)
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (mul_nonpos_of_nonneg_of_nonpos h1 h2)
      have hlin_eq : (1 + Real.sqrt 2) * x - c8 = c8 * (|b| * Real.sqrt 2) := by
        unfold x
        have h1 : (1 + Real.sqrt 2) * (s * (|b| + 1 / Real.sqrt 2)) =
            (1 + Real.sqrt 2) * s * (|b| + 1 / Real.sqrt 2) := by ring1
        rw [h1, hratio]
        have : Real.sqrt 2 * (1 / Real.sqrt 2) = 1 := mul_one_div_cancel sqrt_two_ne_zero
        linear_combination c8 * this
      rcases hmb with ⟨hm, hbp⟩ | ⟨hm, hbn⟩
      · have hm' : nearInt (a - b * Real.sqrt 2) = -1 := hm
        rw [hm] at hp; rw [hm'] at hglt; push_cast at hp hglt
        have hxs : (s * (b - -1 / Real.sqrt 2)) ^ 2 = x ^ 2 := by
          unfold x; rw [abs_of_pos hbp]; ring1
        have hcy : (c8 * (2 * a - b * Real.sqrt 2 - -1)) ^ 2 <
            (c8 - (1 + Real.sqrt 2) * x) ^ 2 := by
          rw [show (c8 - (1 + Real.sqrt 2) * x) ^ 2 = ((1 + Real.sqrt 2) * x - c8) ^ 2 by ring,
            hlin_eq, abs_of_pos hbp]
          exact c8_lt_sq (abs_lt.mpr ⟨lin_lt1 ha1 2 two_pos (le_of_eq (by ring1)),
            lin_lt1 hglt 2 two_pos (le_of_eq (by ring1))⟩)
        rw [hxs] at hp
        exact not_lt_of_ge hp (lin_lt2 hcy hq_le 1 1 one_pos zero_le_one (le_of_eq (by ring1)))
      · have hm' : nearInt (a - b * Real.sqrt 2) = 1 := hm
        rw [hm] at hp; rw [hm'] at hgle; push_cast at hp hgle
        have hxs : (s * (b - 1 / Real.sqrt 2)) ^ 2 = x ^ 2 := by
          unfold x; rw [abs_of_neg hbn]; ring1
        have hcy : (c8 * (2 * a - b * Real.sqrt 2 - 1)) ^ 2 <
            (c8 - (1 + Real.sqrt 2) * x) ^ 2 := by
          rw [show (c8 - (1 + Real.sqrt 2) * x) ^ 2 = ((1 + Real.sqrt 2) * x - c8) ^ 2 by ring,
            hlin_eq, abs_of_neg hbn]
          have hgs : -1 / 2 < a - b * Real.sqrt 2 - 1 :=
            lt_of_le_of_ne hgle (fun h => hne.2 (by linarith only [h]))
          exact c8_lt_sq (abs_lt.mpr ⟨lin_lt1 hgs 2 two_pos (le_of_eq (by ring1)),
            lin_lt1 ha2 2 two_pos (le_of_eq (by ring1))⟩)
        rw [hxs] at hp
        exact not_lt_of_ge hp (lin_lt2 hcy hq_le 1 1 one_pos zero_le_one (le_of_eq (by ring1)))
    rcases hbox with ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _, hb'⟩ | ⟨hm, _, hb'⟩ |
        ⟨hm, _, _, hb'⟩ | ⟨hm, _, _, hb'⟩
    · exact hm0_kill hm
    · exact hm0_kill hm
    · exact hm1_kill (Or.inl ⟨hm, lt_trans (by norm_num1) hb'⟩)
    · exact hm1_kill (Or.inr ⟨hm, lt_trans hb' (by norm_num1)⟩)
    · exact hm1_kill (Or.inl ⟨hm, lt_trans (by norm_num1) hb'⟩)
    · exact hm1_kill (Or.inr ⟨hm, lt_trans hb' (by norm_num1)⟩)
  have hnull : MeasureTheory.volume S = 0 :=
    MeasureTheory.measure_mono_null hS_sub
      (MeasureTheory.measure_union_null Real.volume_singleton Real.volume_singleton)
  rw [hnull, ENNReal.toReal_zero]

private lemma badPhaseSlice_eq_sliceFormula {b : ℝ} (hb : -1 / 2 < b ∧ b < 1 / 2) :
    badPhaseSlice b = sliceFormula b := by
  have hsq2 := sq_sqrt_two
  set c8 : ℝ := Real.cos (Real.pi / 8)
  have hc8 : 0 < c8 := cos_pi_div_eight_pos
  have hc8_sq : c8 ^ 2 = (2 + Real.sqrt 2) / 4 := cos_pi_div_eight_sq
  set s : ℝ := Real.sqrt (1 - Real.sqrt 2 / 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith only [sqrt_two_bounds.2])
  have hs_sq : s ^ 2 = 1 - Real.sqrt 2 / 2 := Real.sq_sqrt (by linarith only [sqrt_two_bounds.2])
  have hsc : 2 * c8 * s = 1 := by
    have h1 : (2 * c8 * s) ^ 2 = 1 ^ 2 := by
      rw [mul_pow, mul_pow, hc8_sq, hs_sq]; linear_combination -((1 : ℝ) / 2) * hsq2
    exact (sq_eq_sq₀ (by positivity) (by norm_num1)).mp h1
  have hratio : (1 + Real.sqrt 2) * s = c8 * Real.sqrt 2 := by
    apply mul_left_cancel₀ (show (2 * c8) ≠ 0 by positivity)
    calc 2 * c8 * ((1 + Real.sqrt 2) * s)
        = (1 + Real.sqrt 2) * (2 * c8 * s) := by ring1
      _ = 1 + Real.sqrt 2 := by rw [hsc, mul_one]
      _ = 2 * c8 ^ 2 * Real.sqrt 2 := by rw [hc8_sq]; linear_combination -((1 : ℝ) / 2) * hsq2
      _ = 2 * c8 * (c8 * Real.sqrt 2) := by ring1
  have hs_shift : s * (1 / 2 + 1 / Real.sqrt 2) = c8 / Real.sqrt 2 := by
    have h1 : (s * (1 / 2 + 1 / Real.sqrt 2)) ^ 2 = (c8 / Real.sqrt 2) ^ 2 := by
      rw [mul_pow, div_pow, hs_sq, hc8_sq]
      field_simp [sqrt_two_ne_zero]
      ring_nf; simp only [sqrt_two_pows.1, sqrt_two_pows.2.1]; ring1
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp h1
  set t1 : ℝ := (1 + Real.sqrt 2 - Real.sqrt (19 - 10 * Real.sqrt 2)) / (8 * c8)
  set t2 : ℝ := (1 + Real.sqrt 2 + Real.sqrt (19 - 10 * Real.sqrt 2)) / (8 * c8)
  have h19 : 0 < 19 - 10 * Real.sqrt 2 := by linarith only [sqrt_two_bounds.2]
  have hr19_bounds : 22 / 10 < Real.sqrt (19 - 10 * Real.sqrt 2) ∧
      Real.sqrt (19 - 10 * Real.sqrt 2) < 221 / 100 := by
    constructor
    · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 22 / 10)]
      exact Real.sqrt_lt_sqrt (by norm_num1) (by linarith only [sqrt_two_bounds.2])
    · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 221 / 100)]
      exact Real.sqrt_lt_sqrt (le_of_lt h19) (by linarith only [sqrt_two_bounds.1])
  have hquad : ∀ x : ℝ, x ^ 2 + (c8 - (1 + Real.sqrt 2) * x) ^ 2 - minimaxBound ^ 2 =
      8 * c8 ^ 2 * (x - t1) * (x - t2) := by
    intro x
    have hsum : t1 + t2 = (1 + Real.sqrt 2) / (4 * c8) := by unfold t1 t2; ring1
    have hprod : 8 * c8 ^ 2 * (t1 * t2) = c8 ^ 2 - minimaxBound ^ 2 := by
      unfold t1 t2
      have hsq19 : Real.sqrt (19 - 10 * Real.sqrt 2) ^ 2 = 19 - 10 * Real.sqrt 2 :=
        Real.sq_sqrt (le_of_lt h19)
      have hmul : (1 + Real.sqrt 2 - Real.sqrt (19 - 10 * Real.sqrt 2)) *
          (1 + Real.sqrt 2 + Real.sqrt (19 - 10 * Real.sqrt 2)) =
          12 * Real.sqrt 2 - 16 := by
        have : (1 + Real.sqrt 2 - Real.sqrt (19 - 10 * Real.sqrt 2)) *
            (1 + Real.sqrt 2 + Real.sqrt (19 - 10 * Real.sqrt 2)) =
            (1 + Real.sqrt 2) ^ 2 - Real.sqrt (19 - 10 * Real.sqrt 2) ^ 2 := by ring1
        rw [this, hsq19]; ring_nf; rw [hsq2]; ring1
      have hprod1 : t1 * t2 = (12 * Real.sqrt 2 - 16) / (64 * c8 ^ 2) := by
        unfold t1 t2
        rw [div_mul_div_comm, hmul]; ring1
      rw [hprod1]
      field_simp [ne_of_gt hc8]
      rw [hc8_sq, minimaxBound_sq]; ring1
    have h1pl : 1 + (1 + Real.sqrt 2) ^ 2 = 8 * c8 ^ 2 := by
      rw [hc8_sq]; linear_combination hsq2
    have hlin : 8 * c8 ^ 2 * (t1 + t2) = 2 * c8 * (1 + Real.sqrt 2) := by
      rw [hsum]; field_simp [ne_of_gt hc8]; ring1
    have hexp : 8 * c8 ^ 2 * (x - t1) * (x - t2) =
        x ^ 2 * (8 * c8 ^ 2) - x * (8 * c8 ^ 2 * (t1 + t2)) + 8 * c8 ^ 2 * (t1 * t2) := by ring1
    rw [hexp, hlin, hprod, ← h1pl]; ring1
  set b1 : ℝ := t1 / s
  set b2 : ℝ := 1 / 2 - (c8 / Real.sqrt 2 - t2) / s
  have hb2_eq : s * (b2 + 1 / Real.sqrt 2) = t2 := by
    unfold b2
    have : s * (1 / 2 - (c8 / Real.sqrt 2 - t2) / s + 1 / Real.sqrt 2) =
        s * (1 / 2 + 1 / Real.sqrt 2) - s * ((c8 / Real.sqrt 2 - t2) / s) := by ring1
    rw [this, hs_shift, mul_div_cancel₀ _ (ne_of_gt hs_pos)]; ring1
  have hb1_bounds : 5 / 100 < b1 ∧ b1 < 6 / 100 := by
    have : b1 = (1 + Real.sqrt 2 - Real.sqrt (19 - 10 * Real.sqrt 2)) / 4 := by
      unfold b1 t1
      rw [div_div, show 8 * c8 * s = 4 * (2 * c8 * s) by ring, hsc, mul_one]
    rw [this]; constructor <;> linarith only [sqrt_two_bounds.1, sqrt_two_bounds.2, hr19_bounds.1,
      hr19_bounds.2]
  have hb2_bounds : 44 / 100 < b2 ∧ b2 < 45 / 100 := by
    have : b2 = 1 / 2 - b1 := by
      unfold b2 b1; congr 1
      have : c8 / Real.sqrt 2 - t2 = t1 := by
        unfold t1 t2; field_simp [ne_of_gt hc8, sqrt_two_ne_zero]
        rw [hc8_sq]; ring_nf; rw [hsq2]; ring1
      rw [this]
    rw [this]; constructor <;> linarith only [hb1_bounds.1, hb1_bounds.2]
  -- Symmetry badPhaseSlice (-b) = badPhaseSlice b would hold a.e.; reduce to 0 <= b vs b < 0
  have phase_iff : ∀ a : ℝ, ∀ m0 : ℤ, nearInt (a - b * Real.sqrt 2) = m0 →
      (minimaxBound ^ 2 ≤ phaseDistSq a b ↔
        minimaxBound ^ 2 - (s * (b - (m0 : ℝ) / Real.sqrt 2)) ^ 2 ≤
          (c8 * (2 * a - b * Real.sqrt 2 - (m0 : ℝ))) ^ 2) := by
    intro a m0 hm
    unfold phaseDistSq
    rw [hm, mul_pow, hs_sq, mul_pow, hc8_sq]
    constructor <;> intro h <;> linarith
  have ht1_lt_t2 : t1 < t2 := by
    unfold t1 t2
    have : 0 < Real.sqrt (19 - 10 * Real.sqrt 2) := Real.sqrt_pos.mpr h19
    exact (div_lt_div_iff_of_pos_right (by positivity)).mpr (by linarith)
  have ht2_lt_M : s * (1 / 2 + 1 / Real.sqrt 2) < minimaxBound := by
    rw [hs_shift]
    have h1 : (c8 / Real.sqrt 2) ^ 2 < minimaxBound ^ 2 := by
      rw [div_pow, hc8_sq, hsq2, minimaxBound_sq]; linarith only [sqrt_two_bounds.2]
    have h2 := sq_lt_sq.mp h1
    rwa [abs_of_pos (by positivity), abs_of_pos minimaxBound_pos] at h2
  set S : Set ℝ := {a : ℝ | -1 / 2 < a ∧ a < 1 / 2 ∧ minimaxBound ^ 2 ≤ phaseDistSq a b}
  unfold badPhaseSlice sliceFormula
  change (MeasureTheory.volume S).toReal =
    if |b| < b1 then
      (c8 - (1 + Real.sqrt 2) * (s * |b|) - Real.sqrt (minimaxBound ^ 2 - (s * |b|) ^ 2)) / c8
    else if b2 < |b| ∧ |b| < 1 / 2 then
      ((1 + Real.sqrt 2) * (s * (|b| + 1 / Real.sqrt 2)) - c8 -
        Real.sqrt (minimaxBound ^ 2 - (s * (|b| + 1 / Real.sqrt 2)) ^ 2)) / c8
    else 0
  have hquad' : ∀ x : ℝ, x ^ 2 + (c8 - (1 + Real.sqrt 2) * x) ^ 2 - minimaxBound ^ 2 =
      (4 + 2 * Real.sqrt 2) * (x - t1) * (x - t2) := fun x => by
    rw [hquad x, hc8_sq]; ring1
  by_cases hcase1 : |b| < b1
  · rw [if_pos hcase1]
    exact badPhaseSlice_case1 hb rfl hc8 hs_pos hratio hquad' rfl hb2_eq hb1_bounds hb2_bounds
      ht1_lt_t2 ht2_lt_M phase_iff hcase1
  · rw [if_neg hcase1]
    by_cases hcase2 : b2 < |b| ∧ |b| < 1 / 2
    · rw [if_pos hcase2]
      exact badPhaseSlice_case2 hb rfl hc8 hc8_sq hs_pos hs_shift ht1_lt_t2 hratio hquad' hb2_eq
        hb2_bounds ht2_lt_M phase_iff hcase2
    · rw [if_neg hcase2]
      exact badPhaseSlice_case3 hb rfl hc8 hs_pos hratio hquad' rfl hb2_eq phase_iff hcase1 hcase2

/-- Exact Lebesgue phase-space integral of the violating locus of `stripBijection`, evaluating in
closed form to `badPairDensity` (OEIS A307110, A307731). -/
theorem integral_badPhaseSlice_eq_badPairDensity :
    (∫ b in (-1 / 2 : ℝ)..(1 / 2 : ℝ), badPhaseSlice b) = badPairDensity := by
  have hsq2 := sq_sqrt_two
  set c8 : ℝ := Real.cos (Real.pi / 8)
  have hc8 : 0 < c8 := cos_pi_div_eight_pos
  have hc8_sq : c8 ^ 2 = (2 + Real.sqrt 2) / 4 := cos_pi_div_eight_sq
  set s : ℝ := Real.sqrt (1 - Real.sqrt 2 / 2)
  have hs_arg : 0 < 1 - Real.sqrt 2 / 2 := s2u_lt (1 / 2) (by norm_num1)
      (eq_nn (732233 / 2500000) (by norm_num1) (by ring1))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hs_arg
  have hs_sq : s ^ 2 = 1 - Real.sqrt 2 / 2 := Real.sq_sqrt hs_arg.le
  have hsc : 2 * c8 * s = 1 := by
    have h1 : (2 * c8 * s) ^ 2 = 1 ^ 2 := by
      rw [mul_pow, mul_pow, hc8_sq, hs_sq]; linear_combination -((1 : ℝ) / 2) * hsq2
    exact (sq_eq_sq₀ (by positivity) (by norm_num1)).mp h1
  set R : ℝ := minimaxBound
  have hR : 0 < R := minimaxBound_pos
  have hR_sq : R ^ 2 = (10 - 5 * Real.sqrt 2) / 4 := minimaxBound_sq
  set t1 : ℝ := (1 + Real.sqrt 2 - Real.sqrt (19 - 10 * Real.sqrt 2)) / (8 * c8)
  set t2 : ℝ := (1 + Real.sqrt 2 + Real.sqrt (19 - 10 * Real.sqrt 2)) / (8 * c8)
  set X0 : ℝ := c8 / Real.sqrt 2
  have h19 : 0 < 19 - 10 * Real.sqrt 2 := s2u_lt 10 (by norm_num1)
      (eq_nn (607233 / 125000) (by norm_num1) (by ring1))
  have hsq19 : Real.sqrt (19 - 10 * Real.sqrt 2) ^ 2 = 19 - 10 * Real.sqrt 2 :=
    Real.sq_sqrt (le_of_lt h19)
  have hr19 : 22 / 10 < Real.sqrt (19 - 10 * Real.sqrt 2) ∧
      Real.sqrt (19 - 10 * Real.sqrt 2) < 221 / 100 :=
    ⟨by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 22 / 10)]
        exact Real.sqrt_lt_sqrt (by norm_num1) (s2u_lt 10 (by norm_num1)
            (eq_nn (2233 / 125000) (by norm_num1) (by ring1))),
     by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 221 / 100)]
        exact Real.sqrt_lt_sqrt (le_of_lt h19) (s2l_lt 10 (by norm_num1)
            (eq_nn (5247 / 200000) (by norm_num1) (by ring1)))⟩
  have ht1_pos : 0 < t1 := by
    unfold t1
    exact div_pos (lin_lt2 sqrt_two_bounds.1 hr19.2.le 1 1 one_pos zero_le_one
      (eq_nn (408427 / 2000000) (by norm_num1) (by ring1))) (by positivity)
  have ht1_t2 : t1 < t2 := by
    unfold t1 t2
    exact (div_lt_div_iff_of_pos_right (by positivity)).mpr
      (lin_lt1 hr19.1 2 two_pos (eq_nn (22 / 5) (by norm_num1) (by ring1)))
  have ht12_sum : t1 + t2 = X0 := by
    unfold t1 t2 X0
    have hsum : (1 + Real.sqrt 2 - Real.sqrt (19 - 10 * Real.sqrt 2)) / (8 * c8) +
        (1 + Real.sqrt 2 + Real.sqrt (19 - 10 * Real.sqrt 2)) / (8 * c8) =
        (1 + Real.sqrt 2) / (4 * c8) := by field_simp [ne_of_gt hc8]; ring1
    rw [hsum]; apply (div_eq_div_iff (by positivity) sqrt_two_ne_zero).mpr
    rw [show c8 * (4 * c8) = 4 * c8 ^ 2 by ring, hc8_sq]; linear_combination hsq2
  have ht2_X0 : t2 < X0 := by rw [← ht12_sum]; exact lt_add_of_pos_left t2 ht1_pos
  have hX0_R : X0 < R := (sq_lt_sq₀ (by unfold X0; positivity) (le_of_lt hR)).mp
    (by unfold X0; rw [div_pow, hc8_sq, hsq2, hR_sq]
        exact s2u_lt (11 / 8) (by norm_num1) (eq_nn (3054563 / 10000000) (by norm_num1) (by ring1)))
  have ht1_R : t1 < R := lt_trans ht1_t2 (lt_trans ht2_X0 hX0_R)
  have ht2_R : t2 < R := lt_trans ht2_X0 hX0_R
  have ht1_eq : Real.sqrt (R ^ 2 - t1 ^ 2) = c8 - (1 + Real.sqrt 2) * t1 := by
    have hnn : 0 ≤ c8 - (1 + Real.sqrt 2) * t1 := by
      have : (1 + Real.sqrt 2) * t1 =
          c8 * ((1 + Real.sqrt 2) * (1 + Real.sqrt 2 - Real.sqrt (19 - 10 * Real.sqrt 2)) /
            (2 * (2 + Real.sqrt 2))) := by
        unfold t1; field_simp [ne_of_gt hc8]; rw [hc8_sq]; ring1
      rw [this]
      have hfr : (1 + Real.sqrt 2) * (1 + Real.sqrt 2 - Real.sqrt (19 - 10 * Real.sqrt 2)) /
          (2 * (2 + Real.sqrt 2)) < 1 := by
        rw [div_lt_one (by positivity)]
        have hm := mul_lt_mul'' (s2u_lt 1 (by norm_num1)
            (eq_nn (107233 / 1250000) (by norm_num1) (by ring1)) :
            1 + Real.sqrt 2 < 5 / 2)
          (lin_lt2 sqrt_two_bounds.2 hr19.1.le 1 1 one_pos zero_le_one
              (eq_nn (44733 / 1250000) (by norm_num1) (by ring1)) :
            1 + Real.sqrt 2 - Real.sqrt (19 - 10 * Real.sqrt 2) < 1 / 4)
          (by positivity)
          (lin_lt2 sqrt_two_bounds.1 hr19.2.le 1 1 one_pos zero_le_one
              (eq_nn (408427 / 2000000) (by norm_num1) (by ring1))).le
        exact lt_trans hm (s2l_lt 2 (by norm_num1)
            (eq_nn (6203427 / 1000000) (by norm_num1) (by ring1)))
      exact (sub_pos.mpr (mul_lt_of_lt_one_right hc8 hfr)).le
    rw [← Real.sqrt_sq hnn]; congr 1
    have hmul1 : (c8 - (1 + Real.sqrt 2) * t1) * (8 * c8) =
        8 * c8 ^ 2 - (1 + Real.sqrt 2) * (1 + Real.sqrt 2 - Real.sqrt (19 - 10 * Real.sqrt 2)) := by
      unfold t1; rw [sub_mul, mul_assoc, div_mul_cancel₀ _ (by positivity)]; ring1
    have hmul0 : t1 ^ 2 * (8 * c8) ^ 2 =
        (1 + Real.sqrt 2 - Real.sqrt (19 - 10 * Real.sqrt 2)) ^ 2 := by
      unfold t1; rw [div_pow, div_mul_cancel₀ _ (by positivity)]
    apply mul_right_cancel₀ (by positivity : (8 * c8 : ℝ) ^ 2 ≠ 0)
    calc (R ^ 2 - t1 ^ 2) * (8 * c8) ^ 2
        = R ^ 2 * (64 * c8 ^ 2) -
            (1 + Real.sqrt 2 - Real.sqrt (19 - 10 * Real.sqrt 2)) ^ 2 := by
          rw [sub_mul, hmul0]; ring1
      _ = (8 * c8 ^ 2 - (1 + Real.sqrt 2) *
            (1 + Real.sqrt 2 - Real.sqrt (19 - 10 * Real.sqrt 2))) ^ 2 := by
          rw [hR_sq, hc8_sq]
          linear_combination (-(1 + (1 + Real.sqrt 2) ^ 2)) * hsq19 +
            (-Real.sqrt 2 ^ 2 + 10 * Real.sqrt 2 - 16 +
              2 * (1 + Real.sqrt 2) * Real.sqrt (19 - 10 * Real.sqrt 2)) * hsq2
      _ = (c8 - (1 + Real.sqrt 2) * t1) ^ 2 * (8 * c8) ^ 2 := by rw [← hmul1, mul_pow]
  have ht2_eq : Real.sqrt (R ^ 2 - t2 ^ 2) = (1 + Real.sqrt 2) * t2 - c8 := by
    have hnn : 0 ≤ (1 + Real.sqrt 2) * t2 - c8 := by
      have : (1 + Real.sqrt 2) * t2 =
          c8 * ((1 + Real.sqrt 2) * (1 + Real.sqrt 2 + Real.sqrt (19 - 10 * Real.sqrt 2)) /
            (2 * (2 + Real.sqrt 2))) := by
        unfold t2; field_simp [ne_of_gt hc8]; rw [hc8_sq]; ring1
      rw [this]
      have hfr : 1 < (1 + Real.sqrt 2) * (1 + Real.sqrt 2 + Real.sqrt (19 - 10 * Real.sqrt 2)) /
          (2 * (2 + Real.sqrt 2)) := by
        rw [one_lt_div (by positivity)]
        have hm := mul_lt_mul'' (s2l_lt 1 (by norm_num1)
            (eq_nn (28427 / 2000000) (by norm_num1) (by ring1)) :
            12 / 5 < 1 + Real.sqrt 2)
          (lin_lt2 sqrt_two_bounds.1 hr19.1.le 1 1 one_pos zero_le_one
              (eq_nn (28427 / 2000000) (by norm_num1) (by ring1)) :
            23 / 5 < 1 + Real.sqrt 2 + Real.sqrt (19 - 10 * Real.sqrt 2))
          (by norm_num1) (by norm_num1)
        exact lt_trans (show 2 * (2 + Real.sqrt 2) < 12 / 5 * (23 / 5) from
          s2u_lt 2 (by norm_num1) (eq_nn (2632233 / 625000) (by norm_num1) (by ring1))) hm
      exact (sub_pos.mpr (lt_mul_of_one_lt_right hc8 hfr)).le
    rw [← Real.sqrt_sq hnn]; congr 1
    have hmul2 : ((1 + Real.sqrt 2) * t2 - c8) * (8 * c8) =
        (1 + Real.sqrt 2) * (1 + Real.sqrt 2 + Real.sqrt (19 - 10 * Real.sqrt 2)) - 8 * c8 ^ 2 := by
      unfold t2; rw [sub_mul, mul_assoc, div_mul_cancel₀ _ (by positivity)]; ring1
    have hmul0 : t2 ^ 2 * (8 * c8) ^ 2 =
        (1 + Real.sqrt 2 + Real.sqrt (19 - 10 * Real.sqrt 2)) ^ 2 := by
      unfold t2; rw [div_pow, div_mul_cancel₀ _ (by positivity)]
    apply mul_right_cancel₀ (by positivity : (8 * c8 : ℝ) ^ 2 ≠ 0)
    calc (R ^ 2 - t2 ^ 2) * (8 * c8) ^ 2
        = R ^ 2 * (64 * c8 ^ 2) -
            (1 + Real.sqrt 2 + Real.sqrt (19 - 10 * Real.sqrt 2)) ^ 2 := by
          rw [sub_mul, hmul0]; ring1
      _ = ((1 + Real.sqrt 2) *
            (1 + Real.sqrt 2 + Real.sqrt (19 - 10 * Real.sqrt 2)) - 8 * c8 ^ 2) ^ 2 := by
          rw [hR_sq, hc8_sq]
          linear_combination (-(1 + (1 + Real.sqrt 2) ^ 2)) * hsq19 +
            (-Real.sqrt 2 ^ 2 + 10 * Real.sqrt 2 - 16 -
              2 * (1 + Real.sqrt 2) * Real.sqrt (19 - 10 * Real.sqrt 2)) * hsq2
      _ = ((1 + Real.sqrt 2) * t2 - c8) ^ 2 * (8 * c8) ^ 2 := by rw [← hmul2, mul_pow]
  set b1 : ℝ := t1 / s
  set b2 : ℝ := 1 / 2 - b1
  have hb1_pos : 0 < b1 := by positivity
  have hb1_lt : b1 < b2 := by
    have hb1e : b1 = (1 + Real.sqrt 2 - Real.sqrt (19 - 10 * Real.sqrt 2)) / 4 := by
      unfold b1 t1
      rw [div_div, show 8 * c8 * s = 4 * (2 * c8 * s) by ring, hsc, mul_one]
    unfold b2; rw [hb1e]
    exact lin_lt2 sqrt_two_bounds.2 hr19.1.le (1 / 2) (1 / 2) (by norm_num1) (by norm_num1)
      (eq_nn (982233 / 2500000) (by norm_num1) (by ring1))
  have hb2_lt : b2 < 1 / 2 := sub_lt_self _ hb1_pos
  have hb2_def : b2 = 1 / 2 - (X0 - t2) / s := by
    unfold b2 b1; congr 2; rw [← ht12_sum, add_sub_cancel_right]
  have hs_shift : s * (1 / 2 + 1 / Real.sqrt 2) = X0 := by
    have : (s * (1 / 2 + 1 / Real.sqrt 2)) ^ 2 = X0 ^ 2 := by
      unfold X0; rw [mul_pow, div_pow, hs_sq, hc8_sq]
      field_simp [sqrt_two_ne_zero]
      ring_nf; simp only [sqrt_two_pows.1, sqrt_two_pows.2.1]; ring1
    exact (sq_eq_sq₀ (by positivity) (by unfold X0; positivity)).mp this
  -- Replace badPhaseSlice with sliceFormula on (-1/2, 1/2), then use even symmetry
  have hcongr : (∫ b in (-1 / 2 : ℝ)..(1 / 2 : ℝ), badPhaseSlice b) =
      ∫ b in (-1 / 2 : ℝ)..(1 / 2 : ℝ), sliceFormula b := by
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ b : ℝ, b ≠ (1 / 2 : ℝ) := by
      rw [MeasureTheory.ae_iff]
      have hset : {b : ℝ | ¬b ≠ (1 / 2 : ℝ)} = {(1 / 2 : ℝ)} := by
        ext b; simp only [Set.mem_singleton_iff, not_not]; rfl
      rw [hset, Real.volume_singleton]
    filter_upwards [hne] with b hbne hmem
    rw [Set.uIoc_of_le (by norm_num1)] at hmem
    exact badPhaseSlice_eq_sliceFormula ⟨hmem.1, lt_of_le_of_ne hmem.2 hbne⟩
  rw [hcongr]
  -- Continuous even integrand g0 agreeing with sliceFormula on (-1/2, 1/2)
  let g1 : ℝ → ℝ := fun x => (c8 - (1 + Real.sqrt 2) * x - Real.sqrt (R ^ 2 - x ^ 2)) / c8
  let g2 : ℝ → ℝ := fun x => ((1 + Real.sqrt 2) * x - c8 - Real.sqrt (R ^ 2 - x ^ 2)) / c8
  let F1 : ℝ → ℝ := fun b =>
    (c8 * (s * b) - (1 + Real.sqrt 2) / 2 * (s * b) ^ 2 - circPrim R (s * b)) / (c8 * s)
  let F2 : ℝ → ℝ := fun b =>
    ((1 + Real.sqrt 2) / 2 * (s * (b + 1 / Real.sqrt 2)) ^ 2 -
      c8 * (s * (b + 1 / Real.sqrt 2)) - circPrim R (s * (b + 1 / Real.sqrt 2))) / (c8 * s)
  have hsf_eq : ∀ b : ℝ, sliceFormula b =
      if |b| < b1 then g1 (s * |b|)
      else if b2 < |b| ∧ |b| < 1 / 2 then g2 (s * (|b| + 1 / Real.sqrt 2))
      else 0 := fun b => by
    rw [hb2_def]; rfl
  have hsb1 : s * b1 = t1 := mul_div_cancel₀ _ (ne_of_gt hs_pos)
  have hX0_pos : 0 < X0 := by unfold X0; positivity
  have hX0_def : X0 = c8 / Real.sqrt 2 := rfl
  have ht12_c8 : c8 * (t1 + t2) = (1 + Real.sqrt 2) / 4 := by
    unfold t1 t2; field_simp [ne_of_gt hc8]; ring1
  have ht12_mul : t1 * t2 = (5 * Real.sqrt 2 - 7) / 4 := by
    unfold t1 t2; rw [div_mul_div_comm]
    apply (div_eq_div_iff (by positivity) (by norm_num1)).mpr
    rw [show 8 * c8 * (8 * c8) = 64 * c8 ^ 2 by ring1, hc8_sq]
    linear_combination -(4 : ℝ) * hsq19 - 76 * hsq2
  clear_value c8 s R t1 t2 X0 b1 b2
  have hF1_deriv : ∀ b ∈ Set.uIcc 0 b1, HasDerivAt F1 (g1 (s * b)) b := by
    intro b hb
    rw [Set.uIcc_of_le (le_of_lt hb1_pos)] at hb
    have hsb : |s * b| < R := by
      rw [abs_of_nonneg (mul_nonneg (le_of_lt hs_pos) hb.1)]
      calc s * b ≤ s * b1 := mul_le_mul_of_nonneg_left hb.2 (le_of_lt hs_pos)
        _ = t1 := hsb1
        _ < R := ht1_R
    have hlin : HasDerivAt (fun x : ℝ => c8 * x - (1 + Real.sqrt 2) / 2 * x ^ 2 - circPrim R x)
        (c8 - (1 + Real.sqrt 2) * (s * b) - Real.sqrt (R ^ 2 - (s * b) ^ 2)) (s * b) := by
      have h1 : HasDerivAt (fun x : ℝ => c8 * x) c8 (s * b) := by
        simpa only [mul_one] using (hasDerivAt_id' (s * b)).const_mul c8
      have h2 : HasDerivAt (fun x : ℝ => (1 + Real.sqrt 2) / 2 * x ^ 2)
          ((1 + Real.sqrt 2) * (s * b)) (s * b) := by
        have hp := ((hasDerivAt_id' (s * b)).pow 2).const_mul ((1 + Real.sqrt 2) / 2)
        have heq : (1 + Real.sqrt 2) / 2 * (((2 : ℕ) : ℝ) * (s * b) ^ (2 - 1) * 1) =
            (1 + Real.sqrt 2) * (s * b) := by
          simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]; ring1
        rwa [heq] at hp
      exact (h1.sub h2).sub (hasDerivAt_circPrim hR hsb)
    have hsc_d : HasDerivAt (fun u : ℝ => s * u) s b := by
      simpa only [mul_one] using (hasDerivAt_id' b).const_mul s
    have hcd := (hlin.comp b hsc_d).div_const (c8 * s)
    rwa [mul_div_mul_right _ c8 (ne_of_gt hs_pos)] at hcd
  have hF2_deriv : ∀ b ∈ Set.uIcc b2 (1 / 2), HasDerivAt F2 (g2 (s * (b + 1 / Real.sqrt 2))) b := by
    intro b hb
    rw [Set.uIcc_of_le (le_of_lt hb2_lt)] at hb
    set xb : ℝ := s * (b + 1 / Real.sqrt 2)
    have hxb : |xb| < R := by
      have hbpos : 0 < b := lt_trans hb1_pos (lt_of_lt_of_le hb1_lt hb.1)
      have hpos : 0 < xb := by unfold xb; positivity
      rw [abs_of_pos hpos]
      calc xb ≤ s * (1 / 2 + 1 / Real.sqrt 2) :=
            mul_le_mul_of_nonneg_left (add_le_add hb.2 le_rfl) hs_pos.le
        _ = X0 := hs_shift
        _ < R := hX0_R
    have hlin : HasDerivAt (fun x : ℝ => (1 + Real.sqrt 2) / 2 * x ^ 2 - c8 * x - circPrim R x)
        ((1 + Real.sqrt 2) * xb - c8 - Real.sqrt (R ^ 2 - xb ^ 2)) xb := by
      have h1 : HasDerivAt (fun x : ℝ => (1 + Real.sqrt 2) / 2 * x ^ 2)
          ((1 + Real.sqrt 2) * xb) xb := by
        have hp := ((hasDerivAt_id' xb).pow 2).const_mul ((1 + Real.sqrt 2) / 2)
        have heq : (1 + Real.sqrt 2) / 2 * (((2 : ℕ) : ℝ) * xb ^ (2 - 1) * 1) =
            (1 + Real.sqrt 2) * xb := by
          simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]; ring1
        rwa [heq] at hp
      have h2 : HasDerivAt (fun x : ℝ => c8 * x) c8 xb := by
        simpa only [mul_one] using (hasDerivAt_id' xb).const_mul c8
      exact (h1.sub h2).sub (hasDerivAt_circPrim hR hxb)
    have hsc_d : HasDerivAt (fun u : ℝ => s * (u + 1 / Real.sqrt 2)) s b := by
      simpa only [mul_one] using ((hasDerivAt_id' b).add_const (1 / Real.sqrt 2)).const_mul s
    have hcd := (hlin.comp b hsc_d).div_const (c8 * s)
    rwa [mul_div_mul_right _ c8 (ne_of_gt hs_pos)] at hcd
  have hcont1 : ContinuousOn (fun b => g1 (s * b)) (Set.uIcc 0 b1) := by
    fun_prop
  have hcont2 : ContinuousOn (fun b => g2 (s * (b + 1 / Real.sqrt 2))) (Set.uIcc b2 (1 / 2)) := by
    fun_prop
  have hint1_val : (∫ b in (0 : ℝ)..b1, g1 (s * b)) = F1 b1 - F1 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF1_deriv hcont1.intervalIntegrable
  have hint2_val : (∫ b in b2..(1 / 2 : ℝ), g2 (s * (b + 1 / Real.sqrt 2))) =
      F2 (1 / 2) - F2 b2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF2_deriv hcont2.intervalIntegrable
  -- Match sliceFormula on (0, b1), (b1, b2), (b2, 1/2)
  have hI1 : (∫ b in (0 : ℝ)..b1, sliceFormula b) = F1 b1 - F1 0 := by
    rw [← hint1_val]
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ b : ℝ, b ≠ b1 := by
      rw [MeasureTheory.ae_iff]
      rw [show {b : ℝ | ¬b ≠ b1} = {b1} from Set.ext fun _ => not_not, Real.volume_singleton]
    filter_upwards [hne] with b hbne hm
    rw [Set.uIoc_of_le (le_of_lt hb1_pos)] at hm
    rw [hsf_eq, abs_of_pos hm.1, if_pos (lt_of_le_of_ne hm.2 hbne)]
  have hI2 : (∫ b in b1..b2, sliceFormula b) = 0 := by
    have : (∫ b in b1..b2, sliceFormula b) = ∫ _ in b1..b2, (0 : ℝ) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with b hm
      rw [Set.uIoc_of_le (le_of_lt hb1_lt)] at hm
      rw [hsf_eq, abs_of_pos (lt_trans hb1_pos hm.1), if_neg (not_lt_of_ge hm.1.le),
        if_neg (fun h => not_lt_of_ge hm.2 h.1)]
    rw [this, intervalIntegral.integral_zero]
  have hI3 : (∫ b in b2..(1 / 2 : ℝ), sliceFormula b) = F2 (1 / 2) - F2 b2 := by
    rw [← hint2_val]
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ b : ℝ, b ≠ (1 / 2 : ℝ) := by
      rw [MeasureTheory.ae_iff]
      rw [show {b : ℝ | ¬b ≠ (1 / 2 : ℝ)} = {1 / 2} from Set.ext fun _ => not_not,
        Real.volume_singleton]
    filter_upwards [hne] with b hbne hm
    rw [Set.uIoc_of_le (le_of_lt hb2_lt)] at hm
    rw [hsf_eq, abs_of_pos (lt_trans (lt_trans hb1_pos hb1_lt) hm.1),
      if_neg (not_lt_of_ge (lt_trans hb1_lt hm.1).le), if_pos ⟨hm.1, lt_of_le_of_ne hm.2 hbne⟩]
  -- Integrability of sliceFormula on subintervals
  have hsf_int1 : IntervalIntegrable sliceFormula MeasureTheory.volume 0 b1 := by
    apply hcont1.intervalIntegrable.congr_ae
    have hne : ∀ᵐ b : ℝ, b ≠ b1 := by
      rw [MeasureTheory.ae_iff]
      rw [show {b : ℝ | ¬b ≠ b1} = {b1} from Set.ext fun _ => not_not, Real.volume_singleton]
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc,
      MeasureTheory.ae_restrict_of_ae hne] with b hm hbne
    rw [Set.uIoc_of_le (le_of_lt hb1_pos)] at hm
    rw [hsf_eq, abs_of_pos hm.1, if_pos (lt_of_le_of_ne hm.2 hbne)]
  have hsf_int2 : IntervalIntegrable sliceFormula MeasureTheory.volume b1 b2 := by
    apply (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with b hm
    rw [Set.uIoc_of_le (le_of_lt hb1_lt)] at hm
    rw [hsf_eq, abs_of_pos (lt_trans hb1_pos hm.1), if_neg (not_lt_of_ge hm.1.le),
      if_neg (fun h => not_lt_of_ge hm.2 h.1)]
  have hsf_int3 : IntervalIntegrable sliceFormula MeasureTheory.volume b2 (1 / 2) := by
    apply hcont2.intervalIntegrable.congr_ae
    have hne : ∀ᵐ b : ℝ, b ≠ (1 / 2 : ℝ) := by
      rw [MeasureTheory.ae_iff]
      rw [show {b : ℝ | ¬b ≠ (1 / 2 : ℝ)} = {1 / 2} from Set.ext fun _ => not_not,
        Real.volume_singleton]
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc,
      MeasureTheory.ae_restrict_of_ae hne] with b hm hbne
    rw [Set.uIoc_of_le (le_of_lt hb2_lt)] at hm
    rw [hsf_eq, abs_of_pos (lt_trans (lt_trans hb1_pos hb1_lt) hm.1),
      if_neg (not_lt_of_ge (lt_trans hb1_lt hm.1).le), if_pos ⟨hm.1, lt_of_le_of_ne hm.2 hbne⟩]
  have hsf_pos_int : IntervalIntegrable sliceFormula MeasureTheory.volume 0 (1 / 2) :=
    (hsf_int1.trans hsf_int2).trans hsf_int3
  have hhalf : (∫ b in (0 : ℝ)..(1 / 2 : ℝ), sliceFormula b) =
      (F1 b1 - F1 0) + (F2 (1 / 2) - F2 b2) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hsf_int1.trans hsf_int2) hsf_int3,
      ← intervalIntegral.integral_add_adjacent_intervals hsf_int1 hsf_int2, hI1, hI2, hI3,
      add_zero]
  have heven : ∀ b : ℝ, sliceFormula (-b) = sliceFormula b := by
    intro b; simp only [hsf_eq, abs_neg]
  have hsf_neg_int : IntervalIntegrable sliceFormula MeasureTheory.volume (-1 / 2) 0 := by
    have h := (hsf_pos_int.comp_sub_left 0 (by simp)).symm
    have h01 : (0 : ℝ) - 1 / 2 = -1 / 2 := by norm_num
    have h00 : (0 : ℝ) - 0 = 0 := by norm_num
    rw [h01, h00] at h
    exact h.congr (fun x _ => by simp only [zero_sub, heven])
  have hneg_eq : (∫ b in (-1 / 2 : ℝ)..0, sliceFormula b) =
      ∫ b in (0 : ℝ)..(1 / 2 : ℝ), sliceFormula b := by
    have h := intervalIntegral.integral_comp_neg sliceFormula (a := (-1 / 2 : ℝ)) (b := 0)
    simpa only [neg_zero, neg_div, neg_neg, one_div, heven] using h
  rw [← intervalIntegral.integral_add_adjacent_intervals hsf_neg_int hsf_pos_int,
    hneg_eq, hhalf]
  -- Algebraic & trigonometric simplification of 2 * ((F1 b1 - F1 0) + (F2 (1/2) - F2 b2))
  have hcs_inv : c8 * s = 1 / 2 := by linear_combination ((1 : ℝ) / 2) * hsc
  have hsb2 : s * (b2 + 1 / Real.sqrt 2) = t2 := by
    rw [hb2_def]
    calc s * (1 / 2 - (X0 - t2) / s + 1 / Real.sqrt 2)
        = s * (1 / 2 + 1 / Real.sqrt 2) - s * ((X0 - t2) / s) := by ring1
      _ = t2 := by rw [hs_shift, mul_div_cancel₀ _ (ne_of_gt hs_pos)]; ring1
  have hF1_0 : F1 0 = 0 := by
    simp only [F1, circPrim, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero, zero_mul, zero_div, Real.arcsin_zero, add_zero]
  rw [hF1_0, sub_zero]
  simp only [F1, F2, hcs_inv, hsb1, hs_shift, hsb2, circPrim, ht1_eq, ht2_eq]
  -- Prove arcsin (t2 / R) - arcsin (t1 / R) = pi / 4
  have hasin_diff : Real.arcsin (t2 / R) - Real.arcsin (t1 / R) = Real.pi / 4 := by
    set α : ℝ := Real.arcsin (t2 / R)
    set β : ℝ := Real.arcsin (t1 / R)
    have hα_mem : 0 < α ∧ α < Real.pi / 2 :=
      ⟨Real.arcsin_pos.mpr (div_pos (lt_trans ht1_pos ht1_t2) hR),
       (Real.arcsin_lt_pi_div_two).mpr ((div_lt_one hR).mpr ht2_R)⟩
    have hβ_mem : 0 < β ∧ β < α :=
      ⟨Real.arcsin_pos.mpr (by positivity),
       Real.arcsin_lt_arcsin (lin_le1 (div_pos ht1_pos hR).le 1 zero_le_one
           (eq_nn 1 (by norm_num1) (by ring1)))
         ((div_lt_div_iff_of_pos_right hR).mpr ht1_t2)
         (le_of_lt ((div_lt_one hR).mpr ht2_R))⟩
    have hdiff_mem : α - β ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨le_trans (neg_nonpos.mpr (by positivity)) (sub_pos.mpr hβ_mem.2).le,
       (lt_trans (sub_lt_self α hβ_mem.1) hα_mem.2).le⟩
    have hcos_eq : ∀ {t : ℝ}, 0 < t → t < R →
        Real.cos (Real.arcsin (t / R)) = Real.sqrt (R ^ 2 - t ^ 2) / R := by
      intro t ht htR
      rw [Real.cos_arcsin, show 1 - (t / R) ^ 2 = (R ^ 2 - t ^ 2) / R ^ 2 by
        field_simp [ne_of_gt hR],
        Real.sqrt_div (le_of_lt (sub_pos.mpr (pow_lt_pow_left₀ htR (le_of_lt ht) (by norm_num1)))),
        Real.sqrt_sq (le_of_lt hR)]
    have hsin : Real.sin (α - β) = Real.sqrt 2 / 2 := by
      have ht2_pos : 0 < t2 := lt_trans ht1_pos ht1_t2
      have ht2_R : t2 < R := lt_trans ht2_X0 hX0_R
      have ht1_R : t1 < R := lt_trans ht1_t2 ht2_R
      unfold α β
      rw [Real.sin_sub, Real.sin_arcsin (le_trans (by norm_num1) (div_pos ht2_pos hR).le)
            (le_of_lt ((div_lt_one hR).mpr ht2_R)),
          Real.sin_arcsin (le_trans (by norm_num1) (div_pos ht1_pos hR).le)
            (le_of_lt ((div_lt_one hR).mpr ht1_R)),
          hcos_eq ht2_pos ht2_R, hcos_eq ht1_pos ht1_R, ht1_eq, ht2_eq]
      have hnum : t2 * (c8 - (1 + Real.sqrt 2) * t1) - ((1 + Real.sqrt 2) * t2 - c8) * t1 =
          c8 * (t1 + t2) - 2 * (1 + Real.sqrt 2) * (t1 * t2) := by ring1
      have h1 := ht12_c8
      have h2 := ht12_mul
      rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, hnum, h1, h2,
        div_eq_iff (mul_ne_zero (ne_of_gt hR) (ne_of_gt hR)), ← sq, hR_sq]
      linear_combination (-(15 : ℝ) / 8) * hsq2
    rw [← Real.sin_pi_div_four] at hsin
    exact Real.injOn_sin hdiff_mem
      ⟨lin_le1 Real.pi_pos.le (3 / 4) (by norm_num1) (le_of_eq (by ring1)),
       lin_le1 Real.pi_pos.le (1 / 4) (by norm_num1) (le_of_eq (by ring1))⟩ hsin
  -- Match X0 / R = (2 + sqrt 2) / (2 * sqrt 5) and X0 * sqrt(R^2 - X0^2) = sqrt(14 - 4*sqrt 2) / 8
  have hX0_div : X0 / R = (2 + Real.sqrt 2) / (2 * Real.sqrt 5) := by
    have hp1 : 0 < X0 / R := div_pos hX0_pos hR
    have hp2 : 0 < (2 + Real.sqrt 2) / (2 * Real.sqrt 5) := by positivity
    have : (X0 / R) ^ 2 = ((2 + Real.sqrt 2) / (2 * Real.sqrt 5)) ^ 2 := by
      rw [hX0_def, div_pow, div_pow, div_pow, hc8_sq, hsq2, hR_sq, mul_pow,
        Real.sq_sqrt (by norm_num1)]
      apply (div_eq_div_iff (ne_of_gt (s2u_lt (5 / 4) (by norm_num1)
          (eq_nn (732233 / 1000000) (by norm_num1) (by ring1))))
        (by norm_num1)).mpr
      linear_combination ((5 : ℝ) / 2 + (5 / 4) * Real.sqrt 2) * hsq2
    exact (sq_eq_sq₀ (le_of_lt hp1) (le_of_lt hp2)).mp this
  have hX0_prod : 2 * X0 * Real.sqrt (R ^ 2 - X0 ^ 2) =
      Real.sqrt (14 - 4 * Real.sqrt 2) / 4 := by
    have h14 : 0 ≤ 14 - 4 * Real.sqrt 2 := (s2u_lt 4 (by norm_num1)
        (eq_nn (2607233 / 312500) (by norm_num1) (by ring1))).le
    have hp1 : 0 ≤ 2 * X0 * Real.sqrt (R ^ 2 - X0 ^ 2) := by positivity
    have hp2 : 0 ≤ Real.sqrt (14 - 4 * Real.sqrt 2) / 4 := by positivity
    have : (2 * X0 * Real.sqrt (R ^ 2 - X0 ^ 2)) ^ 2 =
        (Real.sqrt (14 - 4 * Real.sqrt 2) / 4) ^ 2 := by
      have hRX : 0 ≤ R ^ 2 - X0 ^ 2 :=
        le_of_lt (sub_pos.mpr (pow_lt_pow_left₀ hX0_R hX0_pos.le (by norm_num1)))
      rw [show (2 * X0 * Real.sqrt (R ^ 2 - X0 ^ 2)) ^ 2 =
          4 * X0 ^ 2 * Real.sqrt (R ^ 2 - X0 ^ 2) ^ 2 by ring,
        show (Real.sqrt (14 - 4 * Real.sqrt 2) / 4) ^ 2 =
          Real.sqrt (14 - 4 * Real.sqrt 2) ^ 2 / 16 by ring,
        Real.sq_sqrt hRX, Real.sq_sqrt h14]
      rw [hX0_def, div_pow, hc8_sq, hsq2, hR_sq]
      linear_combination (-(11 : ℝ) / 16) * hsq2
    exact (sq_eq_sq₀ hp1 hp2).mp this
  have halg_X0 : (1 + Real.sqrt 2) * X0 ^ 2 - 2 * c8 * X0 = -Real.sqrt 2 / 8 := by
    have h1s2 : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
      field_simp [sqrt_two_ne_zero]; rw [hsq2]
    have hX02 : X0 ^ 2 = (2 + Real.sqrt 2) / 8 := by rw [hX0_def, div_pow, hc8_sq, hsq2]; ring1
    have hcX : c8 * X0 = (2 + Real.sqrt 2) * Real.sqrt 2 / 8 := by
      rw [hX0_def, div_eq_mul_one_div, h1s2,
        show c8 * (c8 * (Real.sqrt 2 / 2)) = c8 ^ 2 * (Real.sqrt 2 / 2) by ring, hc8_sq]; ring1
    rw [hX02, mul_assoc, hcX]; linear_combination (-(1 : ℝ) / 8) * hsq2
  have halg_t : 2 * c8 * (t1 + t2) = (1 + Real.sqrt 2) / 2 := by
    linear_combination (2 : ℝ) * ht12_c8
  have hgoal : ∀ A : ℝ,
      ((c8 * t1 - (1 + Real.sqrt 2) / 2 * t1 ^ 2 -
          (t1 * (c8 - (1 + Real.sqrt 2) * t1) + R ^ 2 * Real.arcsin (t1 / R)) / 2) / (1 / 2) +
       (((1 + Real.sqrt 2) / 2 * X0 ^ 2 - c8 * X0 -
          (X0 * Real.sqrt (R ^ 2 - X0 ^ 2) + R ^ 2 * A) / 2) / (1 / 2) -
        ((1 + Real.sqrt 2) / 2 * t2 ^ 2 - c8 * t2 -
          (t2 * ((1 + Real.sqrt 2) * t2 - c8) + R ^ 2 * Real.arcsin (t2 / R)) / 2) / (1 / 2))) +
      ((c8 * t1 - (1 + Real.sqrt 2) / 2 * t1 ^ 2 -
          (t1 * (c8 - (1 + Real.sqrt 2) * t1) + R ^ 2 * Real.arcsin (t1 / R)) / 2) / (1 / 2) +
       (((1 + Real.sqrt 2) / 2 * X0 ^ 2 - c8 * X0 -
          (X0 * Real.sqrt (R ^ 2 - X0 ^ 2) + R ^ 2 * A) / 2) / (1 / 2) -
        ((1 + Real.sqrt 2) / 2 * t2 ^ 2 - c8 * t2 -
          (t2 * ((1 + Real.sqrt 2) * t2 - c8) + R ^ 2 * Real.arcsin (t2 / R)) / 2) / (1 / 2))) =
      2 * c8 * (t1 + t2) + 2 * ((1 + Real.sqrt 2) * X0 ^ 2 - 2 * c8 * X0) -
        2 * X0 * Real.sqrt (R ^ 2 - X0 ^ 2) -
        2 * R ^ 2 * (A - (Real.arcsin (t2 / R) - Real.arcsin (t1 / R))) := fun _ => by ring1
  rw [hgoal (Real.arcsin (X0 / R)), halg_t, halg_X0, hX0_prod, hasin_diff, hX0_div, hR_sq]
  unfold badPairDensity; ring1

private lemma arcsin_taylor_enclosure {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1 / 10) :
    w + w ^ 3 / 6 ≤ Real.arcsin w ∧ Real.arcsin w ≤ w + w ^ 3 / 6 + w ^ 5 / 12 := by
  have sub_pos_t : ∀ {t : ℝ}, 0 ≤ t → t ≤ w → 0 < 1 - t ^ 2 := fun ht0 htw => by
    have := pow_le_pow_left₀ ht0 (le_trans htw (le_of_lt hw1)) 2; linarith
  have hc_mid : ContinuousOn (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 2)) (Set.Icc 0 w) :=
    continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.sub (continuousOn_id.pow 2)))
      (fun _ ht => ne_of_gt (Real.sqrt_pos.mpr (sub_pos_t ht.1 ht.2)))
  have hftc : (∫ t in (0 : ℝ)..w, 1 / Real.sqrt (1 - t ^ 2)) = Real.arcsin w := by
    have hd : ∀ t ∈ Set.uIcc 0 w, HasDerivAt Real.arcsin (1 / Real.sqrt (1 - t ^ 2)) t := by
      intro t ht; rw [Set.uIcc_of_le (le_of_lt hw0)] at ht
      exact Real.hasDerivAt_arcsin (by linarith [ht.1]) (by linarith [ht.2])
    have hc : ContinuousOn (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 2)) (Set.uIcc 0 w) := by
      rwa [Set.uIcc_of_le (le_of_lt hw0)]
    simpa only [Real.arcsin_zero, sub_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  have hp1 : (∫ t in (0 : ℝ)..w, (1 + t ^ 2 / 2)) = w + w ^ 3 / 6 := by
    have hd : ∀ t ∈ Set.uIcc 0 w, HasDerivAt (fun x : ℝ => x + x ^ 3 / 6) (1 + t ^ 2 / 2) t := by
      intro t _
      have hp := (hasDerivAt_id' t).add (((hasDerivAt_id' t).pow 3).div_const 6)
      have heq : (1 : ℝ) + ((3 : ℕ) : ℝ) * t ^ (3 - 1) * 1 / 6 = 1 + t ^ 2 / 2 := by
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, mul_one]; ring1
      rwa [heq] at hp
    have hc : ContinuousOn (fun t : ℝ => 1 + t ^ 2 / 2) (Set.uIcc 0 w) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]; norm_num
  have hp2 :
      (∫ t in (0 : ℝ)..w, (1 + t ^ 2 / 2 + 5 * t ^ 4 / 12)) = w + w ^ 3 / 6 + w ^ 5 / 12 := by
    have hd : ∀ t ∈ Set.uIcc 0 w,
        HasDerivAt (fun x : ℝ => x + x ^ 3 / 6 + x ^ 5 / 12)
          (1 + t ^ 2 / 2 + 5 * t ^ 4 / 12) t := by
      intro t _
      have hp := ((hasDerivAt_id' t).add (((hasDerivAt_id' t).pow 3).div_const 6)).add
        (((hasDerivAt_id' t).pow 5).div_const 12)
      have heq : (1 : ℝ) + ((3 : ℕ) : ℝ) * t ^ (3 - 1) * 1 / 6 +
          ((5 : ℕ) : ℝ) * t ^ (5 - 1) * 1 / 12 = 1 + t ^ 2 / 2 + 5 * t ^ 4 / 12 := by
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, mul_one]; ring1
      rwa [heq] at hp
    have hc :
        ContinuousOn (fun t : ℝ => 1 + t ^ 2 / 2 + 5 * t ^ 4 / 12) (Set.uIcc 0 w) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]; norm_num
  have hpw : ∀ t ∈ Set.Icc 0 w,
      1 + t ^ 2 / 2 ≤ 1 / Real.sqrt (1 - t ^ 2) ∧
      1 / Real.sqrt (1 - t ^ 2) ≤ 1 + t ^ 2 / 2 + 5 * t ^ 4 / 12 := by
    intro t ht
    have ht2 : t ^ 2 ≤ 1 / 100 := by
      calc t ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ ht.1 (le_trans ht.2 (le_of_lt hw1)) 2
        _ = 1 / 100 := by norm_num
    have hsp : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr (sub_pos_t ht.1 ht.2)
    have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 :=
      Real.sq_sqrt (le_of_lt (sub_pos_t ht.1 ht.2))
    constructor
    · rw [le_div_iff₀ hsp]
      have h1 : ((1 + t ^ 2 / 2) * Real.sqrt (1 - t ^ 2)) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, hsq]
        have : 1 ^ 2 - (1 + t ^ 2 / 2) ^ 2 * (1 - t ^ 2) = t ^ 4 / 4 * (3 + t ^ 2) := by ring1
        linarith [mul_nonneg (show 0 ≤ t ^ 4 / 4 by positivity) (show 0 ≤ 3 + t ^ 2 by positivity)]
      have h2 := sq_le_sq.mp h1
      rwa [abs_of_pos (by positivity), abs_one] at h2
    · rw [div_le_iff₀ hsp]
      have h1 : 1 ^ 2 ≤ ((1 + t ^ 2 / 2 + 5 * t ^ 4 / 12) * Real.sqrt (1 - t ^ 2)) ^ 2 := by
        rw [mul_pow, hsq]
        have : (1 + t ^ 2 / 2 + 5 * t ^ 4 / 12) ^ 2 * (1 - t ^ 2) - 1 ^ 2 =
            t ^ 4 * (1 / 12 - 2 / 3 * t ^ 2 - 35 / 144 * t ^ 4 - 25 / 144 * t ^ 6) := by ring1
        have ht4 : t ^ 4 ≤ 1 / 10000 := by
          have := pow_le_pow_left₀ (sq_nonneg t) ht2 2; linarith
        have ht6 : t ^ 6 ≤ t ^ 4 := by
          have : t ^ 6 = t ^ 4 * t ^ 2 := by ring1
          rw [this]; exact mul_le_of_le_one_right (by positivity) (by linarith)
        linarith [mul_nonneg (show 0 ≤ t ^ 4 by positivity)
          (show 0 ≤ 1 / 12 - 2 / 3 * t ^ 2 - 35 / 144 * t ^ 4 - 25 / 144 * t ^ 6 by
            linarith [sq_nonneg t, sq_nonneg (t ^ 2)])]
      have h2 := sq_le_sq.mp h1
      rwa [abs_one, abs_of_pos (by positivity)] at h2
  rw [← hp2, ← hp1, ← hftc]
  exact ⟨intervalIntegral.integral_mono_on (le_of_lt hw0)
      (by fun_prop : ContinuousOn (fun t : ℝ => 1 + t ^ 2 / 2) _).intervalIntegrable
      (hc_mid.intervalIntegrable_of_Icc (le_of_lt hw0)) (fun t ht => (hpw t ht).1),
    intervalIntegral.integral_mono_on (le_of_lt hw0)
      (hc_mid.intervalIntegrable_of_Icc (le_of_lt hw0))
      (by fun_prop :
        ContinuousOn (fun t : ℝ => 1 + t ^ 2 / 2 + 5 * t ^ 4 / 12) _).intervalIntegrable
      (fun t ht => (hpw t ht).2)⟩

/-- Tight rational bounds on `badPairDensity` (`0.009558400...`) and the four-point affected
fraction `4 * badPairDensity` (`0.038233600...`) of `repairedBijection` (OEIS A307110, A307731). -/
theorem badPairDensity_bounds :
    9558 / 1000000 < badPairDensity ∧
    badPairDensity < 9559 / 1000000 ∧
    38233 / 1000000 < 4 * badPairDensity ∧
    4 * badPairDensity < 38236 / 1000000 := by
  have hsq2 := sq_sqrt_two
  set u : ℝ := (2 + Real.sqrt 2) / (2 * Real.sqrt 5)
  set r14 : ℝ := Real.sqrt (14 - 4 * Real.sqrt 2)
  have h14_pos : 0 < 14 - 4 * Real.sqrt 2 := s2u_lt (4) (by norm_num1)
      (eq_nn (2607233 / 312500) (by norm_num1) (by ring1))
  have hr14_sq : r14 ^ 2 = 14 - 4 * Real.sqrt 2 := Real.sq_sqrt h14_pos.le
  set r10 : ℝ := Real.sqrt 10
  have hr10_pos : 0 < r10 := Real.sqrt_pos.mpr (by norm_num1)
  set w : ℝ := (2 + Real.sqrt 2 - r14) / (2 * r10)
  have hr14_b : (28884503 : ℝ) / 10000000 < r14 ∧ r14 < 28884506 / 10000000 :=
    ⟨by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 28884503 / 10000000)]
        exact Real.sqrt_lt_sqrt (by norm_num1) (s2u_lt (4) (by norm_num1)
            (eq_nn (46442991 / 100000000000000) (by norm_num1) (by ring1))),
     by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 28884506 / 10000000)]
        exact Real.sqrt_lt_sqrt h14_pos.le (s2l_lt 4 (by norm_num1)
            (eq_nn (21716009 / 25000000000000) (by norm_num1) (by ring1)))⟩
  have hr10_b : (31622776 : ℝ) / 10000000 < r10 ∧ r10 < 31622777 / 10000000 :=
    ⟨by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 31622776 / 10000000)]
        exact Real.sqrt_lt_sqrt (by norm_num1) (by norm_num1),
     by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 31622777 / 10000000)]
        exact Real.sqrt_lt_sqrt (by norm_num1) (by norm_num1)⟩
  have hw_b : (831303 : ℝ) / 10000000 < w ∧ w < 831306 / 10000000 := by
    unfold w; constructor
    · rw [lt_div_iff₀ (by positivity)]
      exact lin_lt3 sqrt_two_bounds.1 hr14_b.2.le hr10_b.2.le 1 1 (831303 / 5000000)
        one_pos zero_le_one (by norm_num1)
            (eq_nn (35611569 / 50000000000000) (by norm_num1) (by ring1))
    · rw [div_lt_iff₀ (by positivity)]
      exact lin_lt3 sqrt_two_bounds.2 hr14_b.1.le hr10_b.1.le 1 1 (831306 / 5000000)
        one_pos zero_le_one (by norm_num1)
            (eq_nn (2401591 / 3125000000000) (by norm_num1) (by ring1))
  have hu_b : 0 < u ∧ u < 1 := by
    unfold u
    refine ⟨by positivity, (div_lt_one (by positivity)).mpr ?_⟩
    exact lin_lt2 sqrt_two_bounds.2 sqrt_five_bounds.1.le 1 2 one_pos zero_le_two
      (eq_nn (2644801 / 2500000) (by norm_num1) (by ring1))
  have hasin_w : Real.arcsin u - Real.pi / 4 = Real.arcsin w := by
    set θ : ℝ := Real.arcsin u - Real.pi / 4
    have hθ1 : -(Real.pi / 2) ≤ θ := by
      unfold θ
      exact lin_le2 (Real.arcsin_pos.mpr hu_b.1).le Real.pi_pos.le 1 (1 / 4)
        zero_le_one (by norm_num1) (le_of_eq (by ring1))
    have hθ2 : θ ≤ Real.pi / 2 := by
      unfold θ
      exact lin_le2 (Real.arcsin_lt_pi_div_two.mpr hu_b.2).le Real.pi_pos.le 1 (1 / 4)
        zero_le_one (by norm_num1) (le_of_eq (by ring1))
    have hcos_u : Real.cos (Real.arcsin u) = r14 / (2 * Real.sqrt 5) := by
      rw [Real.cos_arcsin]
      have : 1 - u ^ 2 = (r14 / (2 * Real.sqrt 5)) ^ 2 := by
        unfold u
        simp only [div_pow, hr14_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
        linear_combination (-(1 : ℝ) / 20) * hsq2
      rw [this, Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) (by positivity))]
    have hsin : Real.sin θ = w := by
      unfold θ
      rw [Real.sin_sub, Real.sin_arcsin (lin_le1 hu_b.1.le 1 zero_le_one
          (eq_nn 1 (by norm_num1) (by ring1)))
        hu_b.2.le, hcos_u, Real.cos_pi_div_four, Real.sin_pi_div_four]
      unfold u w
      have hr10_eq : r10 = Real.sqrt 5 * Real.sqrt 2 := by
        unfold r10; rw [← Real.sqrt_mul (by norm_num1)]; norm_num
      rw [hr10_eq]
      have hs5 : Real.sqrt 5 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num1))
      field_simp [hs5, sqrt_two_ne_zero]; rw [hsq2]
    rw [← hsin, Real.arcsin_sin hθ1 hθ2]
  have hw_pos : 0 < w := lt_trans (by norm_num1) hw_b.1
  have hasin_enc : w + w ^ 3 / 6 ≤ Real.arcsin w ∧
      Real.arcsin w ≤ w + w ^ 3 / 6 + w ^ 5 / 12 :=
    arcsin_taylor_enclosure hw_pos (lt_trans hw_b.2 (by norm_num1))
  have hmu_eq : badPairDensity =
      (r10 / 2 - 5 * (2 - Real.sqrt 2) / 2) * w -
        5 * (2 - Real.sqrt 2) / 2 * (Real.arcsin w - w) := by
    unfold badPairDensity
    change (2 + Real.sqrt 2 - r14) / 4 -
      5 * (2 - Real.sqrt 2) / 2 * (Real.arcsin u - Real.pi / 4) = _
    rw [hasin_w]
    have : (2 + Real.sqrt 2 - r14) / 4 = r10 / 2 * w := by
      unfold w; field_simp [ne_of_gt hr10_pos]; ring1
    rw [this]; ring1
  have hc1_b : (1166725 : ℝ) / 10000000 < r10 / 2 - 5 * (2 - Real.sqrt 2) / 2 ∧
      r10 / 2 - 5 * (2 - Real.sqrt 2) / 2 < 1166729 / 10000000 :=
    ⟨lin_lt2 hr10_b.1 sqrt_two_bounds.1.le (1 / 2) (5 / 2) (by norm_num1) (by norm_num1)
        (eq_nn (1 / 20000000) (by norm_num1) (by ring1)),
     lin_lt2 hr10_b.2 sqrt_two_bounds.2.le (1 / 2) (5 / 2) (by norm_num1) (by norm_num1)
        (eq_nn (1 / 20000000) (by norm_num1) (by ring1))⟩
  have hc2_b : (1464465 : ℝ) / 1000000 < 5 * (2 - Real.sqrt 2) / 2 ∧
      5 * (2 - Real.sqrt 2) / 2 < 1464467 / 1000000 :=
    ⟨s2u_lt (5 / 2) (by norm_num1) (eq_nn (1 / 1000000) (by norm_num1) (by ring1)),
     s2l_lt (5 / 2) (by norm_num1) (eq_nn (3 / 4000000) (by norm_num1) (by ring1))⟩
  have hw3_b : (831303 / 10000000 : ℝ) ^ 3 < w ^ 3 ∧ w ^ 3 < (831306 / 10000000 : ℝ) ^ 3 :=
    ⟨pow_lt_pow_left₀ hw_b.1 (by norm_num1) (by norm_num1),
     pow_lt_pow_left₀ hw_b.2 hw_pos.le (by norm_num1)⟩
  have hw5_u : w ^ 5 < (84 / 1000 : ℝ) ^ 5 :=
    pow_lt_pow_left₀ (lt_trans hw_b.2 (by norm_num1)) hw_pos.le (by norm_num1)
  rw [hmu_eq]
  have ht1_lo : (9699019 : ℝ) / 1000000000 < (r10 / 2 - 5 * (2 - Real.sqrt 2) / 2) * w :=
    lt_trans (by norm_num1) (mul_lt_mul'' hc1_b.1 hw_b.1 (by norm_num1) (by norm_num1))
  have ht1_hi : (r10 / 2 - 5 * (2 - Real.sqrt 2) / 2) * w < (9699089 : ℝ) / 1000000000 :=
    lt_trans (mul_lt_mul'' hc1_b.2 hw_b.2 (lt_trans (by norm_num1) hc1_b.1).le hw_pos.le)
      (by norm_num1)
  have hd_lo : (957472 : ℝ) / 10000000000 < Real.arcsin w - w :=
    lin_lt2 hw3_b.1 hasin_enc.1 (1 / 6) 1 (by norm_num1) zero_le_one
        (eq_nn (313285551709 / 2000000000000000000000) (by norm_num1) (by ring1))
  have hd_hi : Real.arcsin w - w < (960970 : ℝ) / 10000000000 :=
    lin_lt3 hw3_b.2 hw5_u.le hasin_enc.2 (1 / 6) (1 / 12) 1 (by norm_num1) (by norm_num1)
      zero_le_one (eq_nn (24201116641 / 250000000000000000000) (by norm_num1) (by ring1))
  have ht2_lo : (1402184 : ℝ) / 10000000000 < 5 * (2 - Real.sqrt 2) / 2 * (Real.arcsin w - w) :=
    lt_trans (by norm_num1) (mul_lt_mul'' hc2_b.1 hd_lo (by norm_num1) (by norm_num1))
  have ht2_hi : 5 * (2 - Real.sqrt 2) / 2 * (Real.arcsin w - w) < (1407310 : ℝ) / 10000000000 :=
    lt_trans (mul_lt_mul'' hc2_b.2 hd_hi (lt_trans (by norm_num1) hc2_b.1).le
      (lt_trans (by norm_num1) hd_lo).le) (by norm_num1)
  have hmu_lo : (955828 : ℝ) / 100000000 < (r10 / 2 - 5 * (2 - Real.sqrt 2) / 2) * w -
      5 * (2 - Real.sqrt 2) / 2 * (Real.arcsin w - w) :=
    lin_lt2 ht1_lo ht2_hi.le 1 1 one_pos zero_le_one
        (eq_nn (1 / 125000000) (by norm_num1) (by ring1))
  have hmu_hi : (r10 / 2 - 5 * (2 - Real.sqrt 2) / 2) * w -
      5 * (2 - Real.sqrt 2) / 2 * (Real.arcsin w - w) < (955888 : ℝ) / 100000000 :=
    lin_lt2 ht1_hi ht2_lo.le 1 1 one_pos zero_le_one
        (eq_nn (47 / 5000000000) (by norm_num1) (by ring1))
  exact ⟨lt_trans (by norm_num1) hmu_lo, lt_trans hmu_hi (by norm_num1),
    lin_lt1 hmu_lo 4 (by norm_num1) (eq_nn (3 / 25000000) (by norm_num1) (by ring1)),
    lin_lt1 hmu_hi 4 (by norm_num1) (eq_nn (3 / 6250000) (by norm_num1) (by ring1))⟩

/-! ### Section 8. Nibbled Pell Diamonds and Sharp Universal Lower Bound -/

private lemma pellPair_props (k : ℕ) :
    let p : ℤ := ((pellPair k).1 : ℤ)
    let q : ℤ := ((pellPair k).2 : ℤ)
    p ^ 2 - 2 * q ^ 2 = 1 ∧ p % 2 = 1 ∧ q % 2 = 0 ∧ (3 : ℤ) ^ (k + 1) ≤ p ∧ 2 ≤ q := by
  induction k with
  | zero => simp only [pellPair, Nat.cast_ofNat]; omega
  | succ k ih =>
    dsimp only at ih ⊢
    set p : ℤ := ((pellPair k).1 : ℤ)
    set q : ℤ := ((pellPair k).2 : ℤ)
    have hp1 : ((pellPair (k + 1)).1 : ℤ) = 3 * p + 4 * q := by simp only [pellPair]; push_cast; rfl
    have hq1 : ((pellPair (k + 1)).2 : ℤ) = 2 * p + 3 * q := by simp only [pellPair]; push_cast; rfl
    rw [hp1, hq1]
    refine ⟨by linear_combination 1 * ih.1, by omega, by omega, ?_, by omega⟩
    have : (3 : ℤ) ^ (k + 1 + 1) = 3 * (3 : ℤ) ^ (k + 1) := by ring1
    linarith [ih.2.2.2.1, ih.2.2.2.2]

private lemma diamond_card (M : ℕ) :
    ((Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)).filter
      (fun g : ℤ × ℤ => g.1.natAbs + g.2.natAbs ≤ M)).card =
      M ^ 2 + (M + 1) ^ 2 := by
  induction M with
  | zero =>
    have : ((Finset.Icc (0 : ℤ) 0 ×ˢ Finset.Icc (0 : ℤ) 0).filter
        (fun g : ℤ × ℤ => g.1.natAbs + g.2.natAbs ≤ 0)) = {(0, 0)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton,
        Prod.mk.injEq]
      omega
    simp only [Nat.cast_zero, neg_zero, this, Finset.card_singleton]; norm_num
  | succ M ih =>
    set D : ℕ → Finset (ℤ × ℤ) := fun m =>
      (Finset.Icc (-(m : ℤ)) (m : ℤ) ×ˢ Finset.Icc (-(m : ℤ)) (m : ℤ)).filter
        (fun g : ℤ × ℤ => g.1.natAbs + g.2.natAbs ≤ m)
    set R : Finset (ℤ × ℤ) :=
      (Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) ×ˢ
        Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ)).filter
        (fun g : ℤ × ℤ => g.1.natAbs + g.2.natAbs = M + 1)
    have hunion : D (M + 1) = D M ∪ R := by
      ext ⟨x, y⟩
      simp only [D, R, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      push_cast; omega
    have hdisj : Disjoint (D M) R :=
      Finset.disjoint_left.mpr (fun ⟨x, y⟩ h1 h2 => by
        simp only [D, R, Finset.mem_filter] at h1 h2; omega)
    -- Biject R with Fin 4 x Fin (M + 1)
    let emb : Fin 4 × Fin (M + 1) → ℤ × ℤ := fun ⟨c, t⟩ =>
      let j : ℤ := (t.1 : ℤ)
      let K : ℤ := (M : ℤ) + 1
      if c.1 = 0 then (K - j, j)
      else if c.1 = 1 then (-j, K - j)
      else if c.1 = 2 then (-(K - j), -j)
      else (j, -(K - j))
    have hR_eq : R = Finset.univ.image emb := by
      ext ⟨x, y⟩
      simp only [R, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_image,
        Finset.mem_univ, true_and, emb]
      constructor
      · rintro ⟨_, hsum⟩
        by_cases hx : 0 < x ∧ 0 ≤ y
        · refine ⟨(⟨0, by omega⟩, ⟨y.toNat, by omega⟩), ?_⟩
          simp only [↓reduceIte, Prod.mk.injEq]; omega
        · by_cases hy : x ≤ 0 ∧ 0 < y
          · refine ⟨(⟨1, by omega⟩, ⟨(-x).toNat, by omega⟩), ?_⟩
            simp only [show ¬(1 = 0) by omega, ↓reduceIte, Prod.mk.injEq]; omega
          · by_cases hx2 : x < 0 ∧ y ≤ 0
            · refine ⟨(⟨2, by omega⟩, ⟨(-y).toNat, by omega⟩), ?_⟩
              simp only [show ¬(2 = 0) by omega, show ¬(2 = 1) by omega, ↓reduceIte,
                Prod.mk.injEq]; omega
            · refine ⟨(⟨3, by omega⟩, ⟨x.toNat, by omega⟩), ?_⟩
              simp only [show ¬(3 = 0) by omega, show ¬(3 = 1) by omega, show ¬(3 = 2) by omega,
                ↓reduceIte, Prod.mk.injEq]; omega
      · rintro ⟨⟨⟨c, hc⟩, ⟨t, ht⟩⟩, heq⟩
        dsimp only [emb] at heq
        interval_cases c <;> simp only [Nat.reduceEqDiff, ↓reduceIte, Prod.mk.injEq] at heq <;>
          omega
    have hemb_inj : Function.Injective emb := by
      rintro ⟨⟨c1, hc1⟩, ⟨t1, ht1⟩⟩ ⟨⟨c2, hc2⟩, ⟨t2, ht2⟩⟩ heq
      dsimp only [emb] at heq
      interval_cases c1 <;> interval_cases c2 <;>
        simp only [Nat.reduceEqDiff, ↓reduceIte, Prod.mk.injEq] at heq <;>
        (first | omega | exact Prod.ext rfl (Fin.ext (show t1 = t2 by omega)))
    have hR_card : R.card = 4 * (M + 1) := by
      rw [hR_eq, Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
    change (D (M + 1)).card = _
    rw [hunion, Finset.card_union_of_disjoint hdisj, ih, hR_card]
    ring1

private lemma pell_ext_bound {M N : ℤ} {η : ℝ}
    (hη_pos : 0 < η) (hη_small : η < 1 / 8)
    (hMN_id : (N : ℝ) - 1 / 2 - (M : ℝ) / Real.sqrt 2 = (Real.sqrt 2 - 2) / 4 - η)
    (s d w z : ℤ) (hs : s ≤ M) (hpar : (d - s) % 2 = 0) (hw : N ≤ w)
    (hnotD : s = M →
      ¬((d - M) % 2 = 0 ∧
        |(((⌊(d : ℝ) / Real.sqrt 2⌋ : ℤ) : ℝ) + 1 / 2) - (d : ℝ) / Real.sqrt 2| <
          3 * Real.sqrt 2 / 4 - 1)) :
    minimaxBound ^ 2 - (2 + Real.sqrt 2) / 2 * η ≤
      (((w : ℝ) + 1 / 2) - (s : ℝ) / Real.sqrt 2) ^ 2 +
        (((z : ℝ) + 1 / 2) - (d : ℝ) / Real.sqrt 2) ^ 2 := by
  have hsq2 := sq_sqrt_two
  set Δ : ℝ := 3 * Real.sqrt 2 / 4 - 1
  have hΔ_b : 60 / 1000 < Δ ∧ Δ < 61 / 1000 :=
    ⟨s2l_lt (3 / 4) (by norm_num1)
        (by unfold Δ; exact eq_nn (5281 / 8000000) (by norm_num1) (by ring1)),
     s2u_lt (3 / 4) (by norm_num1)
         (by unfold Δ; exact eq_nn (1699 / 5000000) (by norm_num1) (by ring1))⟩
  have htwin1 : ((2 + Real.sqrt 2) / 4) ^ 2 + Δ ^ 2 = minimaxBound ^ 2 := by
    unfold Δ; rw [minimaxBound_sq]; linear_combination (5 / 8) * hsq2
  have hwN : (N : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  rcases eq_or_lt_of_le hs with hsM | hslt
  · rw [hsM]
    have h1 : (2 + Real.sqrt 2) / 4 - η ≤ ((w : ℝ) + 1 / 2) - (M : ℝ) / Real.sqrt 2 := by
      linarith only [hMN_id, hwN]
    have h1p : 0 < (2 + Real.sqrt 2) / 4 - η := by linarith [sqrt_two_bounds.1, hη_small]
    have h2 : Δ ≤ |((z : ℝ) + 1 / 2) - (d : ℝ) / Real.sqrt 2| := by
      set vd : ℤ := ⌊(d : ℝ) / Real.sqrt 2⌋
      by_cases hzv : z = vd
      · rw [hzv]; by_contra hlt; exact hnotD hsM ⟨hsM ▸ hpar, not_le.mp hlt⟩
      · have hfl1 : (vd : ℝ) ≤ (d : ℝ) / Real.sqrt 2 := Int.floor_le _
        have hfl2 : (d : ℝ) / Real.sqrt 2 < (vd : ℝ) + 1 := Int.lt_floor_add_one _
        rcases lt_or_gt_of_ne hzv with hlt | hgt
        · have : (z : ℝ) ≤ (vd : ℝ) - 1 := by exact_mod_cast (show z ≤ vd - 1 by omega)
          rw [abs_of_neg (by linarith)]; linarith [hΔ_b.2]
        · have : (vd : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast (show vd + 1 ≤ z by omega)
          rw [abs_of_pos (by linarith)]; linarith [hΔ_b.2]
    have hsq1 : ((2 + Real.sqrt 2) / 4 - η) ^ 2 ≤
        (((w : ℝ) + 1 / 2) - (M : ℝ) / Real.sqrt 2) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt h1p) h1 2
    have hsq2' : Δ ^ 2 ≤ (((z : ℝ) + 1 / 2) - (d : ℝ) / Real.sqrt 2) ^ 2 := by
      rw [← sq_abs (((z : ℝ) + 1 / 2) - (d : ℝ) / Real.sqrt 2)]
      exact pow_le_pow_left₀ (by linarith [hΔ_b.1]) h2 2
    have hexp : ((2 + Real.sqrt 2) / 4 - η) ^ 2 =
        ((2 + Real.sqrt 2) / 4) ^ 2 - (2 + Real.sqrt 2) / 2 * η + η ^ 2 := by ring1
    linarith [htwin1, hexp, sq_nonneg η]
  · have hsM1 : (s : ℝ) ≤ (M : ℝ) - 1 := by exact_mod_cast (show s ≤ M - 1 by omega)
    have h1s : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := div_sqrt_two_one
    have h1 : (2 + 3 * Real.sqrt 2) / 4 - η ≤ ((w : ℝ) + 1 / 2) - (s : ℝ) / Real.sqrt 2 := by
      have : (s : ℝ) / Real.sqrt 2 ≤ (M : ℝ) / Real.sqrt 2 - Real.sqrt 2 / 2 := by
        rw [← h1s, ← sub_div]
        exact (div_le_div_iff_of_pos_right sqrt_two_pos).mpr hsM1
      linarith [hMN_id]
    have hmb_le : minimaxBound ^ 2 ≤ ((w : ℝ) + 1 / 2 - (s : ℝ) / Real.sqrt 2) ^ 2 := by
      have hlo : (1 : ℝ) ≤ (w : ℝ) + 1 / 2 - (s : ℝ) / Real.sqrt 2 := by
        linarith [sqrt_two_bounds.1, hη_small]
      have hsq1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hlo 2
      rw [minimaxBound_sq]; linarith [sqrt_two_bounds.1]
    have hdrop : 0 ≤ (2 + Real.sqrt 2) / 2 * η :=
      mul_nonneg (by linarith [sqrt_two_bounds.1]) (le_of_lt hη_pos)
    linarith [sq_nonneg (((z : ℝ) + 1 / 2) - (d : ℝ) / Real.sqrt 2)]

private lemma pell_rem_bound {M N : ℤ} {η : ℝ}
    (hη_pos : 0 < η) (hη_small : η < 1 / 8)
    (hMN_id : (N : ℝ) - 1 / 2 - (M : ℝ) / Real.sqrt 2 = (Real.sqrt 2 - 2) / 4 - η)
    (s d d0 : ℤ) (hs : s ≤ M) (hpar : (d - s) % 2 = 0)
    (hd0_par : (d0 - M) % 2 = 0)
    (hd0_close : |(((⌊(d0 : ℝ) / Real.sqrt 2⌋ : ℤ) : ℝ) + 1 / 2) - (d0 : ℝ) / Real.sqrt 2| <
      3 * Real.sqrt 2 / 4 - 1)
    (hne : s = M → d ≠ d0) :
    minimaxBound ^ 2 - (2 + Real.sqrt 2) / 2 * η ≤
      (((N : ℝ) - 1 / 2) - (s : ℝ) / Real.sqrt 2) ^ 2 +
        ((((⌊(d0 : ℝ) / Real.sqrt 2⌋ : ℤ) : ℝ) + 1 / 2) - (d : ℝ) / Real.sqrt 2) ^ 2 := by
  have hsq2 := sq_sqrt_two
  set Δ : ℝ := 3 * Real.sqrt 2 / 4 - 1
  set vd0 : ℤ := ⌊(d0 : ℝ) / Real.sqrt 2⌋
  have hΔ_b : 60 / 1000 < Δ ∧ Δ < 61 / 1000 :=
    ⟨s2l_lt (3 / 4) (by norm_num1)
        (by unfold Δ; exact eq_nn (5281 / 8000000) (by norm_num1) (by ring1)),
     s2u_lt (3 / 4) (by norm_num1)
         (by unfold Δ; exact eq_nn (1699 / 5000000) (by norm_num1) (by ring1))⟩
  have h1s : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := div_sqrt_two_one
  have htwin2 : (3 * Real.sqrt 2 / 4 - 1 / 2) ^ 2 + (1 / Real.sqrt 2 - Δ) ^ 2 =
      minimaxBound ^ 2 := by
    have hsub : 1 / Real.sqrt 2 - Δ = 1 - Real.sqrt 2 / 4 := by unfold Δ; rw [h1s]; ring1
    rw [hsub, minimaxBound_sq]; linear_combination (5 / 8) * hsq2
  have hdrop : 0 ≤ (2 + Real.sqrt 2) / 2 * η :=
    mul_nonneg (by linarith [sqrt_two_bounds.1]) (le_of_lt hη_pos)
  rcases eq_or_lt_of_le hs with hsM | hslt
  · rw [hsM]
    have hdd := hne hsM
    have hparM : (d - M) % 2 = 0 := hsM ▸ hpar
    have h2r : (2 : ℝ) ≤ |(d0 : ℝ) - (d : ℝ)| := by
      rw [← Int.cast_sub, ← Int.cast_abs]
      exact_mod_cast (show (2 : ℤ) ≤ |d0 - d| from le_abs.mpr (by omega))
    have hdiv : Real.sqrt 2 ≤ |(d0 : ℝ) / Real.sqrt 2 - (d : ℝ) / Real.sqrt 2| := by
      rw [← sub_div, abs_div, abs_of_pos sqrt_two_pos, le_div_iff₀ sqrt_two_pos,
        Real.mul_self_sqrt (by norm_num1)]
      exact h2r
    have htri := abs_sub_abs_le_abs_sub ((d0 : ℝ) / Real.sqrt 2 - (d : ℝ) / Real.sqrt 2)
      ((d0 : ℝ) / Real.sqrt 2 - ((vd0 : ℝ) + 1 / 2))
    rw [show (d0 : ℝ) / Real.sqrt 2 - (d : ℝ) / Real.sqrt 2 -
      ((d0 : ℝ) / Real.sqrt 2 - ((vd0 : ℝ) + 1 / 2)) =
      ((vd0 : ℝ) + 1 / 2) - (d : ℝ) / Real.sqrt 2 by ring] at htri
    have hc2 : |(d0 : ℝ) / Real.sqrt 2 - ((vd0 : ℝ) + 1 / 2)| < Δ := by
      rw [abs_sub_comm]; exact hd0_close
    have h1 : (1 : ℝ) ≤ |((vd0 : ℝ) + 1 / 2) - (d : ℝ) / Real.sqrt 2| := by
      linarith [sqrt_two_bounds.1, hΔ_b.2]
    have h2 : (1 : ℝ) ^ 2 ≤ (((vd0 : ℝ) + 1 / 2) - (d : ℝ) / Real.sqrt 2) ^ 2 := by
      rw [← sq_abs (((vd0 : ℝ) + 1 / 2) - (d : ℝ) / Real.sqrt 2)]
      exact pow_le_pow_left₀ (by norm_num1) h1 2
    rw [minimaxBound_sq]
    linarith [sq_nonneg (((N : ℝ) - 1 / 2) - (M : ℝ) / Real.sqrt 2), sqrt_two_bounds.1]
  · by_cases hs1 : s = M - 1
    · subst hs1
      have h1 : 3 * Real.sqrt 2 / 4 - 1 / 2 - η ≤
          ((N : ℝ) - 1 / 2) - ((M - 1 : ℤ) : ℝ) / Real.sqrt 2 := by
        push_cast; rw [sub_div, h1s]; linarith [hMN_id]
      have h1p : 0 < 3 * Real.sqrt 2 / 4 - 1 / 2 - η := by linarith [sqrt_two_bounds.1, hη_small]
      have hd1 : (1 : ℝ) ≤ |(d0 : ℝ) - (d : ℝ)| := by
        rw [← Int.cast_sub, ← Int.cast_abs]
        exact_mod_cast (show (1 : ℤ) ≤ |d0 - d| from le_abs.mpr (by omega))
      have hdif : 1 / Real.sqrt 2 - Δ ≤ |((vd0 : ℝ) + 1 / 2) - (d : ℝ) / Real.sqrt 2| := by
        have hdiv : 1 / Real.sqrt 2 ≤ |(d0 : ℝ) / Real.sqrt 2 - (d : ℝ) / Real.sqrt 2| := by
          rw [← sub_div, abs_div, abs_of_pos sqrt_two_pos]
          exact (div_le_div_iff_of_pos_right sqrt_two_pos).mpr hd1
        have := abs_sub_abs_le_abs_sub ((d0 : ℝ) / Real.sqrt 2 - (d : ℝ) / Real.sqrt 2)
          ((d0 : ℝ) / Real.sqrt 2 - ((vd0 : ℝ) + 1 / 2))
        rw [show (d0 : ℝ) / Real.sqrt 2 - (d : ℝ) / Real.sqrt 2 -
          ((d0 : ℝ) / Real.sqrt 2 - ((vd0 : ℝ) + 1 / 2)) =
          ((vd0 : ℝ) + 1 / 2) - (d : ℝ) / Real.sqrt 2 by ring] at this
        have hc2 : |(d0 : ℝ) / Real.sqrt 2 - ((vd0 : ℝ) + 1 / 2)| < Δ := by
          rw [abs_sub_comm]; exact hd0_close
        linarith
      have hsqx : (3 * Real.sqrt 2 / 4 - 1 / 2 - η) ^ 2 ≤
          (((N : ℝ) - 1 / 2) - ((M - 1 : ℤ) : ℝ) / Real.sqrt 2) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt h1p) h1 2
      have hsqy : (1 / Real.sqrt 2 - Δ) ^ 2 ≤
          (((vd0 : ℝ) + 1 / 2) - (d : ℝ) / Real.sqrt 2) ^ 2 := by
        rw [← sq_abs (((vd0 : ℝ) + 1 / 2) - (d : ℝ) / Real.sqrt 2)]
        exact pow_le_pow_left₀ (by rw [h1s]; linarith [sqrt_two_bounds.1, hΔ_b.2]) hdif 2
      have hcoef : 2 * (3 * Real.sqrt 2 / 4 - 1 / 2) * η ≤ (2 + Real.sqrt 2) / 2 * η :=
        mul_le_mul_of_nonneg_right (by linarith [sqrt_two_bounds.2]) (le_of_lt hη_pos)
      linarith [htwin2, sq_nonneg η]
    · have hs2' : (s : ℝ) ≤ (M : ℝ) - 2 := by exact_mod_cast (show s ≤ M - 2 by omega)
      have h1 : (1 : ℝ) ≤ ((N : ℝ) - 1 / 2) - (s : ℝ) / Real.sqrt 2 := by
        have h2s : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
          field_simp [sqrt_two_ne_zero]; rw [hsq2]
        have : (s : ℝ) / Real.sqrt 2 ≤ (M : ℝ) / Real.sqrt 2 - Real.sqrt 2 := by
          have hsub2 : (M : ℝ) / Real.sqrt 2 - Real.sqrt 2 = ((M : ℝ) - 2) / Real.sqrt 2 := by
            rw [sub_div, h2s]
          rw [hsub2]
          exact (div_le_div_iff_of_pos_right sqrt_two_pos).mpr hs2'
        linarith [hMN_id, sqrt_two_bounds.1, hη_small]
      have hsq1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h1 2
      rw [minimaxBound_sq]
      linarith [sq_nonneg (((vd0 : ℝ) + 1 / 2) - (d : ℝ) / Real.sqrt 2), sqrt_two_bounds.1]

private lemma pell_eight_cases {M N : ℤ} {η : ℝ} {Dk : Finset ℤ}
    (hη_pos : 0 < η) (hη_small : η < 1 / 8)
    (hMN_id : (N : ℝ) - 1 / 2 - (M : ℝ) / Real.sqrt 2 = (Real.sqrt 2 - 2) / 4 - η)
    (hDk : ∀ d ∈ Dk, (d - M) % 2 = 0 ∧
      |(((⌊(d : ℝ) / Real.sqrt 2⌋ : ℤ) : ℝ) + 1 / 2) - (d : ℝ) / Real.sqrt 2| <
        3 * Real.sqrt 2 / 4 - 1)
    (hDk_mk : ∀ d : ℤ, -M ≤ d → d ≤ M → (d - M) % 2 = 0 →
      |(((⌊(d : ℝ) / Real.sqrt 2⌋ : ℤ) : ℝ) + 1 / 2) - (d : ℝ) / Real.sqrt 2| <
        3 * Real.sqrt 2 / 4 - 1 → d ∈ Dk)
    (x y u v : ℤ)
    (hxyM : x + y ≤ M ∧ -(x + y) ≤ M ∧ y - x ≤ M ∧ -(y - x) ≤ M ∧ -M ≤ y - x ∧ -M ≤ x + y)
    (hn0 : ∀ d ∈ Dk, ((M - d) / 2, (M + d) / 2) ≠ (x, y))
    (hn1 : ∀ d ∈ Dk, ((-M - d) / 2, (-M + d) / 2) ≠ (x, y))
    (hn2 : ∀ d ∈ Dk, ((d - M) / 2, (d + M) / 2) ≠ (x, y))
    (hn3 : ∀ d ∈ Dk, ((d + M) / 2, (d - M) / 2) ≠ (x, y))
    (huv : (∃ d0 ∈ Dk,
        (u = N - 1 ∧ v = ⌊(d0 : ℝ) / Real.sqrt 2⌋) ∨
        (u = -N ∧ v = ⌊(d0 : ℝ) / Real.sqrt 2⌋) ∨
        (u = ⌊(d0 : ℝ) / Real.sqrt 2⌋ ∧ v = N - 1) ∨
        (u = ⌊(d0 : ℝ) / Real.sqrt 2⌋ ∧ v = -N)) ∨
      (N ≤ u ∨ u ≤ -N - 1 ∨ N ≤ v ∨ v ≤ -N - 1)) :
    minimaxBound ^ 2 - (2 + Real.sqrt 2) / 2 * η ≤
      (((u : ℝ) + 1 / 2) - ((x + y : ℤ) : ℝ) / Real.sqrt 2) ^ 2 +
        (((v : ℝ) + 1 / 2) - ((y - x : ℤ) : ℝ) / Real.sqrt 2) ^ 2 := by
  have hpar1 : (y - x - (x + y)) % 2 = 0 := by omega
  have hpar2 : (y - x - -(x + y)) % 2 = 0 := by omega
  have hpar3 : (x + y - (y - x)) % 2 = 0 := by omega
  have hpar4 : (x + y - -(y - x)) % 2 = 0 := by omega
  rcases huv with ⟨d0, hd0, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      (hu | hu | hv | hv)
  · have hrb := pell_rem_bound hη_pos hη_small hMN_id (x + y) (y - x) d0 hxyM.1 hpar1
      (hDk d0 hd0).1 (hDk d0 hd0).2 (fun _ _ => hn0 d0 hd0 (Prod.ext (by omega) (by omega)))
    rwa [show ((N : ℝ) - 1 / 2) = ((N - 1 : ℤ) : ℝ) + 1 / 2 by push_cast; ring] at hrb
  · have hrb := pell_rem_bound hη_pos hη_small hMN_id (-(x + y)) (y - x) d0 hxyM.2.1 hpar2
      (hDk d0 hd0).1 (hDk d0 hd0).2 (fun _ _ => hn1 d0 hd0 (Prod.ext (by omega) (by omega)))
    have he : (((N : ℝ) - 1 / 2) - ((-(x + y) : ℤ) : ℝ) / Real.sqrt 2) ^ 2 =
        ((((-N : ℤ) : ℝ) + 1 / 2) - ((x + y : ℤ) : ℝ) / Real.sqrt 2) ^ 2 := by
      push_cast; simp only [div_eq_mul_inv]; ring1
    rwa [he] at hrb
  · have hrb := pell_rem_bound hη_pos hη_small hMN_id (y - x) (x + y) d0 hxyM.2.2.1 hpar3
      (hDk d0 hd0).1 (hDk d0 hd0).2 (fun _ _ => hn2 d0 hd0 (Prod.ext (by omega) (by omega)))
    rw [show ((N : ℝ) - 1 / 2) = ((N - 1 : ℤ) : ℝ) + 1 / 2 by push_cast; ring] at hrb
    linarith only [hrb]
  · have hrb := pell_rem_bound hη_pos hη_small hMN_id (-(y - x)) (x + y) d0 hxyM.2.2.2.1 hpar4
      (hDk d0 hd0).1 (hDk d0 hd0).2 (fun _ _ => hn3 d0 hd0 (Prod.ext (by omega) (by omega)))
    have he : (((N : ℝ) - 1 / 2) - ((-(y - x) : ℤ) : ℝ) / Real.sqrt 2) ^ 2 =
        ((((-N : ℤ) : ℝ) + 1 / 2) - ((y - x : ℤ) : ℝ) / Real.sqrt 2) ^ 2 := by
      push_cast; simp only [div_eq_mul_inv]; ring1
    linarith only [hrb, he]
  · exact pell_ext_bound hη_pos hη_small hMN_id (x + y) (y - x) u v hxyM.1 hpar1 hu
      (fun _ hc => hn0 (y - x) (hDk_mk _ hxyM.2.2.2.2.1 hxyM.2.2.1 hc.1 hc.2)
        (Prod.ext (by omega) (by omega)))
  · have heb := pell_ext_bound hη_pos hη_small hMN_id (-(x + y)) (y - x) (-u - 1) v hxyM.2.1
      hpar2 (by omega) (fun _ hc => hn1 (y - x) (hDk_mk _ hxyM.2.2.2.2.1 hxyM.2.2.1 hc.1 hc.2)
        (Prod.ext (by omega) (by omega)))
    have he : ((((-u - 1 : ℤ) : ℝ) + 1 / 2) - ((-(x + y) : ℤ) : ℝ) / Real.sqrt 2) ^ 2 =
        (((u : ℝ) + 1 / 2) - ((x + y : ℤ) : ℝ) / Real.sqrt 2) ^ 2 := by
      push_cast; simp only [div_eq_mul_inv]; ring1
    rwa [he] at heb
  · have heb := pell_ext_bound hη_pos hη_small hMN_id (y - x) (x + y) v u hxyM.2.2.1 hpar3 hv
      (fun _ hc => hn2 (x + y) (hDk_mk _ hxyM.2.2.2.2.2 hxyM.1 hc.1 hc.2)
        (Prod.ext (by omega) (by omega)))
    linarith only [heb]
  · have heb := pell_ext_bound hη_pos hη_small hMN_id (-(y - x)) (x + y) (-v - 1) u hxyM.2.2.2.1
      hpar4 (by omega) (fun _ hc => hn3 (x + y) (hDk_mk _ hxyM.2.2.2.2.2 hxyM.1 hc.1 hc.2)
        (Prod.ext (by omega) (by omega)))
    have he : ((((-v - 1 : ℤ) : ℝ) + 1 / 2) - ((-(y - x) : ℤ) : ℝ) / Real.sqrt 2) ^ 2 =
        (((v : ℝ) + 1 / 2) - ((y - x : ℤ) : ℝ) / Real.sqrt 2) ^ 2 := by
      push_cast; simp only [div_eq_mul_inv]; ring1
    linarith only [heb, he]

/-- Explicit finite nibbled Pell-diamond Hall obstruction: for every `k : N`, there exist finite
subsets `A, B` of `Z^2` with `A.card = B.card + 1` and `B.card <= q_k^2` such that every `g in A`
and every `h not in B` have squared displacement strictly exceeding `minimaxBound^2 - 1 / (2 * p_k)`
at translation `(0, 1 / sqrt 2)`. -/
theorem nibbled_pell_diamond_finite_lower_bound (k : ℕ) :
    ∃ A B : Finset (ℤ × ℤ),
      A.card = B.card + 1 ∧
      B.card ≤ (pellPair k).2 ^ 2 ∧
      ∀ g ∈ A, ∀ h : ℤ × ℤ, h ∉ B →
        minimaxBound ^ 2 - 1 / (2 * ((pellPair k).1 : ℝ)) <
          planeDist (stdGrid g) (rotQuarterPiGrid h + (0, 1 / Real.sqrt 2)) ^ 2 := by
  classical
  have hpell := pellPair_props k
  set p : ℤ := ((pellPair k).1 : ℤ)
  set q : ℤ := ((pellPair k).2 : ℤ)
  set Mn : ℕ := ((pellPair k).1 - 1) / 2
  set M : ℤ := (Mn : ℤ)
  set N : ℤ := q / 2
  have hpM : p = 2 * M + 1 := by dsimp only [p, M, Mn]; have := hpell.2.1; omega
  have hqN : q = 2 * N := by dsimp only [q, N]; have := hpell.2.2.1; omega
  have hN_pos : 1 ≤ N := by have := hpell.2.2.2.2; omega
  have hM_pos : 1 ≤ M := by
    have h3 : (3 : ℤ) ≤ 3 ^ (k + 1) :=
      le_trans (by norm_num : (3 : ℤ) ≤ 3 ^ 1) (pow_le_pow_right₀ (by norm_num1) (by omega))
    have := hpell.2.2.2.1; omega
  have hsq2 := sq_sqrt_two
  set η : ℝ := ((p : ℝ) - (q : ℝ) * Real.sqrt 2) / (2 * Real.sqrt 2)
  have hp_gt : (q : ℝ) * Real.sqrt 2 < (p : ℝ) := by
    have : (p : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2 = 1 := by exact_mod_cast hpell.1
    have hqp : 0 < (q : ℝ) * Real.sqrt 2 := by
      have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show (0 : ℤ) < q by omega)
      positivity
    have hpp : 0 < (p : ℝ) := by exact_mod_cast (show (0 : ℤ) < p by omega)
    exact (sq_lt_sq₀ (le_of_lt hqp) (le_of_lt hpp)).mp (by rw [mul_pow, hsq2]; linarith)
  have hη_pos : 0 < η := div_pos (by linarith) (by positivity)
  have hη_ub : η < 2 / (7 * Real.sqrt 2 * (p : ℝ)) := by
    have hp1 : (p : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2 = 1 := by exact_mod_cast hpell.1
    have hsum : ((p : ℝ) - (q : ℝ) * Real.sqrt 2) * ((p : ℝ) + (q : ℝ) * Real.sqrt 2) = 1 := by
      linear_combination hp1 - (q : ℝ) ^ 2 * hsq2
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show (3 : ℤ) ≤ p by omega)
    have hpp : 0 < (p : ℝ) := by linarith
    have hq0 : 0 ≤ (q : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ q by omega)
    have hq_gt : 3 / 4 * (p : ℝ) < (q : ℝ) * Real.sqrt 2 := by
      have hp9 : (9 : ℝ) ≤ (p : ℝ) ^ 2 := by
        simpa only [show (3 : ℝ) ^ 2 = 9 by norm_num] using
          pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hp3 2
      exact (sq_lt_sq₀ (by positivity) (by positivity)).mp (by
        rw [mul_pow, mul_pow, hsq2]; linarith)
    have hgt : 7 / 4 * (p : ℝ) < (p : ℝ) + (q : ℝ) * Real.sqrt 2 := by linarith
    have hdif : (p : ℝ) - (q : ℝ) * Real.sqrt 2 < 4 / (7 * (p : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]
      have hm := mul_lt_mul_of_pos_left hgt
        (show 0 < (p : ℝ) - (q : ℝ) * Real.sqrt 2 by linarith [hp_gt])
      linarith
    unfold η
    rw [div_lt_iff₀ (by positivity)]
    have : 2 / (7 * Real.sqrt 2 * (p : ℝ)) * (2 * Real.sqrt 2) = 4 / (7 * (p : ℝ)) := by
      field_simp [sqrt_two_ne_zero, ne_of_gt hpp]; ring1
    linarith
  have hMN_id : (N : ℝ) - 1 / 2 - (M : ℝ) / Real.sqrt 2 = (Real.sqrt 2 - 2) / 4 - η := by
    unfold η
    have hp' : (p : ℝ) = 2 * (M : ℝ) + 1 := by exact_mod_cast hpM
    have hq' : (q : ℝ) = 2 * (N : ℝ) := by exact_mod_cast hqN
    rw [hp', hq']
    apply mul_right_cancel₀ (show (4 * Real.sqrt 2) ≠ 0 by positivity)
    calc ((N : ℝ) - 1 / 2 - (M : ℝ) / Real.sqrt 2) * (4 * Real.sqrt 2)
        = (4 * (N : ℝ) - 2) * Real.sqrt 2 - 4 * (M : ℝ) := by
          field_simp [sqrt_two_ne_zero]; ring1
      _ = ((Real.sqrt 2 - 2) / 4 -
            (2 * (M : ℝ) + 1 - 2 * (N : ℝ) * Real.sqrt 2) / (2 * Real.sqrt 2)) *
            (4 * Real.sqrt 2) := by
          have hd2 : ∀ a : ℝ, a / (2 * Real.sqrt 2) * (4 * Real.sqrt 2) = 2 * a := fun a => by
            field_simp [sqrt_two_ne_zero]; ring1
          symm
          rw [sub_mul, hd2, show (Real.sqrt 2 - 2) / 4 * (4 * Real.sqrt 2) =
            (Real.sqrt 2 - 2) * Real.sqrt 2 by ring]
          linear_combination hsq2
  set Δ : ℝ := 3 * Real.sqrt 2 / 4 - 1
  have hΔ_b : 60 / 1000 < Δ ∧ Δ < 61 / 1000 :=
    ⟨s2l_lt (3 / 4) (by norm_num1)
        (by unfold Δ; exact eq_nn (5281 / 8000000) (by norm_num1) (by ring1)),
     s2u_lt (3 / 4) (by norm_num1)
         (by unfold Δ; exact eq_nn (1699 / 5000000) (by norm_num1) (by ring1))⟩
  -- Sharp twin-obstacle identities are applied via `pell_ext_bound` and `pell_rem_bound`
  -- Base diamond A0 and base square B0
  set A0 : Finset (ℤ × ℤ) :=
    (Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M).filter
      (fun g : ℤ × ℤ => g.1.natAbs + g.2.natAbs ≤ Mn)
  set B0 : Finset (ℤ × ℤ) := Finset.Icc (-N) (N - 1) ×ˢ Finset.Icc (-N) (N - 1)
  have hA0_card : A0.card = (pellPair k).2 ^ 2 + 1 := by
    have hdc := diamond_card Mn
    change A0.card = Mn ^ 2 + (Mn + 1) ^ 2 at hdc
    have hiden : (M ^ 2 + (M + 1) ^ 2 : ℤ) = q ^ 2 + 1 := by
      have hp1 : p ^ 2 - 2 * q ^ 2 = 1 := hpell.1
      rw [show p = 2 * M + 1 by omega] at hp1; linarith
    have hiden' : ((Mn ^ 2 + (Mn + 1) ^ 2 : ℕ) : ℤ) = (((pellPair k).2 ^ 2 + 1 : ℕ) : ℤ) := by
      push_cast; exact hiden
    rw [hdc, Int.ofNat.inj hiden']
  have hB0_card : B0.card = (pellPair k).2 ^ 2 := by
    simp only [B0, Finset.card_product, Int.card_Icc]
    have h1 : (N - 1 + 1 - -N).toNat = (pellPair k).2 := by dsimp only [q] at hqN; omega
    rw [h1, sq]
  clear_value η N
  -- Nibble index set Dk
  let vOf : ℤ → ℤ := fun d => ⌊(d : ℝ) / Real.sqrt 2⌋
  have hη_small : η < 1 / 8 := by
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      have hk1 : (3 : ℤ) ≤ 3 ^ (k + 1) := by
        calc (3 : ℤ) = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ (k + 1) := pow_le_pow_right₀ (by norm_num1) (by omega)
      exact_mod_cast le_trans hk1 hpell.2.2.2.1
    have h1 : (16 : ℝ) < 7 * Real.sqrt 2 * (p : ℝ) := by
      have := mul_le_mul_of_nonneg_left hp3 (show 0 ≤ 7 * Real.sqrt 2 by
        linarith only [sqrt_two_bounds.1])
      linarith [sqrt_two_bounds.1]
    exact lt_trans hη_ub ((div_lt_div_iff₀ (by linarith) (by norm_num1)).mpr (by linarith))
  set Dk : Finset ℤ := (Finset.Icc (-M) M).filter (fun d : ℤ =>
    (d - M) % 2 = 0 ∧ |((vOf d : ℝ) + 1 / 2) - (d : ℝ) / Real.sqrt 2| < Δ)
  have hDk_props : ∀ d ∈ Dk,
      |d| ≤ M - 2 ∧ -N + 1 ≤ vOf d ∧ vOf d ≤ N - 2 := by
    intro d hd
    simp only [Dk, Finset.mem_filter, Finset.mem_Icc] at hd
    rcases hd with ⟨⟨hd1, hd2⟩, hpar, hclose⟩
    have habs := abs_lt.mp hclose
    have hMd : (M : ℝ) / Real.sqrt 2 = (N : ℝ) - Real.sqrt 2 / 4 + η := by
      linear_combination -1 * hMN_id
    have hnotM : d ≠ M ∧ d ≠ -M := by
      constructor <;> rintro rfl
      · have hv : vOf M = N - 1 := by
          change ⌊(M : ℝ) / Real.sqrt 2⌋ = N - 1
          rw [Int.floor_eq_iff, hMd]; push_cast
          exact ⟨lin_le2 sqrt_two_bounds.2.le hη_pos.le (1 / 4) 1 (by norm_num1) zero_le_one
              (eq_nn (3232233 / 5000000) (by norm_num1) (by ring1)),
            lin_lt2 hη_small sqrt_two_bounds.1.le 1 (1 / 4) one_pos (by norm_num1)
              (eq_nn (1828427 / 8000000) (by norm_num1) (by ring1))⟩
        rw [hv, hMd] at habs; push_cast at habs
        exact not_lt_of_gt habs.1
          (lin_lt3 hΔ_b.2 hη_pos.le sqrt_two_bounds.2.le 1 1 (1 / 4) one_pos zero_le_one
            (by norm_num1) (eq_nn (427233 / 5000000) (by norm_num1) (by ring1)))
      · have hnegM : ((-M : ℤ) : ℝ) / Real.sqrt 2 = -((M : ℝ) / Real.sqrt 2) := by
          push_cast; ring1
        have hv : vOf (-M) = -N := by
          change ⌊((-M : ℤ) : ℝ) / Real.sqrt 2⌋ = -N
          rw [Int.floor_eq_iff, hnegM, hMd]; push_cast
          exact ⟨lin_le2 sqrt_two_bounds.1.le hη_small.le (1 / 4) 1 (by norm_num1) zero_le_one
              (eq_nn (1828427 / 8000000) (by norm_num1) (by ring1)),
            lin_lt2 hη_pos sqrt_two_bounds.2.le 1 (1 / 4) one_pos (by norm_num1)
              (eq_nn (3232233 / 5000000) (by norm_num1) (by ring1))⟩
        rw [hv, hnegM, hMd] at habs; push_cast at habs
        exact not_lt_of_gt habs.2
          (lin_lt3 hΔ_b.2 hη_pos.le sqrt_two_bounds.2.le 1 1 (1 / 4) one_pos zero_le_one
            (by norm_num1) (eq_nn (427233 / 5000000) (by norm_num1) (by ring1)))
    have hdM2 : |d| ≤ M - 2 := abs_le.mpr ⟨by omega, by omega⟩
    have hMd_ub : ((M : ℝ) - 2) / Real.sqrt 2 < (N : ℝ) - 1 := by
      have h2s : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
        field_simp [sqrt_two_ne_zero]; rw [hsq2]
      rw [sub_div, hMd, h2s]
      exact lin_lt2 hη_small sqrt_two_bounds.1.le 1 (5 / 4) one_pos (by norm_num1)
        (eq_nn (1028427 / 1600000) (by norm_num1) (by ring1))
    have hdl : -((M : ℝ) - 2) ≤ (d : ℝ) := by
      have : -(M - 2) ≤ d := (abs_le.mp hdM2).1; exact_mod_cast this
    have hdu : (d : ℝ) ≤ (M : ℝ) - 2 := by
      have : d ≤ M - 2 := (abs_le.mp hdM2).2; exact_mod_cast this
    have hv_hi : vOf d ≤ N - 2 := by
      have h1 : (d : ℝ) / Real.sqrt 2 < ((N - 1 : ℤ) : ℝ) := by
        push_cast
        exact lt_of_le_of_lt ((div_le_div_iff_of_pos_right sqrt_two_pos).mpr hdu) hMd_ub
      have : vOf d < N - 1 := Int.floor_lt.mpr h1
      omega
    have hv_lo : -N + 1 ≤ vOf d := by
      have h1 : ((-N + 1 : ℤ) : ℝ) < (d : ℝ) / Real.sqrt 2 := by
        push_cast
        have : -(((M : ℝ) - 2) / Real.sqrt 2) ≤ (d : ℝ) / Real.sqrt 2 := by
          rw [← neg_div]; exact (div_le_div_iff_of_pos_right sqrt_two_pos).mpr hdl
        linarith
      exact Int.le_floor.mpr (le_of_lt h1)
    exact ⟨hdM2, hv_lo, hv_hi⟩
  have hvOf_inj : Set.InjOn vOf (Dk : Set ℤ) := by
    intro d1 hd1 d2 hd2 heq
    simp only [Finset.mem_coe, Dk, Finset.mem_filter] at hd1 hd2
    have h1 := abs_lt.mp hd1.2.2
    have h2 := abs_lt.mp hd2.2.2
    rw [heq] at h1
    have hdif : |(d1 : ℝ) - (d2 : ℝ)| < 2 * Δ * Real.sqrt 2 := by
      have : |(d1 : ℝ) / Real.sqrt 2 - (d2 : ℝ) / Real.sqrt 2| < 2 * Δ :=
        abs_lt.mpr ⟨by linarith, by linarith⟩
      rw [← sub_div, abs_div, abs_of_pos sqrt_two_pos, div_lt_iff₀ sqrt_two_pos] at this
      exact this
    have hlt1 : |(d1 : ℝ) - (d2 : ℝ)| < 1 :=
      lt_trans hdif (lt_trans (mul_lt_mul''
        (show 2 * Δ < 122 / 1000 from lin_lt1 hΔ_b.2 2 two_pos (le_of_eq (by ring1)))
        sqrt_two_bounds.2
        (lin_le1 hΔ_b.1.le 2 zero_le_two (eq_nn (3 / 25) (by norm_num1) (by ring1))) (by norm_num))
            (by norm_num))
    have h1' := abs_lt.mp hlt1
    have hi1 : (-1 : ℤ) < d1 - d2 := by exact_mod_cast h1'.1
    have hi2 : d1 - d2 < 1 := by exact_mod_cast h1'.2
    omega
  -- Four-branch embeddings into A0 and B0
  let embA : Fin 4 × ℤ → ℤ × ℤ := fun ⟨c, d⟩ =>
    if c.1 = 0 then ((M - d) / 2, (M + d) / 2)
    else if c.1 = 1 then ((-M - d) / 2, (-M + d) / 2)
    else if c.1 = 2 then ((d - M) / 2, (d + M) / 2)
    else ((d + M) / 2, (d - M) / 2)
  let embB : Fin 4 × ℤ → ℤ × ℤ := fun ⟨c, d⟩ =>
    if c.1 = 0 then (N - 1, vOf d)
    else if c.1 = 1 then (-N, vOf d)
    else if c.1 = 2 then (vOf d, N - 1)
    else (vOf d, -N)
  set S4 : Finset (Fin 4 × ℤ) := Finset.univ ×ˢ Dk
  set Arem : Finset (ℤ × ℤ) := S4.image embA
  set Brem : Finset (ℤ × ℤ) := S4.image embB
  have hArem_sub : Arem ⊆ A0 := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨⟨⟨c, hc⟩, d⟩, hmem, rfl⟩
    simp only [S4, Finset.mem_product, Finset.mem_univ, true_and] at hmem
    have hdp := abs_le.mp (hDk_props d hmem).1
    have hpar : (d - M) % 2 = 0 := (Finset.mem_filter.mp hmem).2.1
    simp only [A0, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, embA]
    dsimp only [M] at *
    interval_cases c <;> simp only [Nat.reduceEqDiff, ↓reduceIte] <;> omega
  have hBrem_sub : Brem ⊆ B0 := by
    intro h hh
    rcases Finset.mem_image.mp hh with ⟨⟨⟨c, hc⟩, d⟩, hmem, rfl⟩
    simp only [S4, Finset.mem_product, Finset.mem_univ, true_and] at hmem
    have hdp := hDk_props d hmem
    simp only [B0, Finset.mem_product, Finset.mem_Icc, embB]
    interval_cases c <;> simp only [Nat.reduceEqDiff, ↓reduceIte] <;> omega
  have hembA_inj : Set.InjOn embA (S4 : Set (Fin 4 × ℤ)) := by
    rintro ⟨⟨c1, hc1⟩, d1⟩ h1 ⟨⟨c2, hc2⟩, d2⟩ h2 heq
    simp only [Finset.mem_coe, S4, Finset.mem_product, Finset.mem_univ, true_and] at h1 h2
    have hp1 := abs_le.mp (hDk_props d1 h1).1
    have hp2 := abs_le.mp (hDk_props d2 h2).1
    have hr1 : (d1 - M) % 2 = 0 := (Finset.mem_filter.mp h1).2.1
    have hr2 : (d2 - M) % 2 = 0 := (Finset.mem_filter.mp h2).2.1
    dsimp only [embA] at heq
    clear * - hc1 hc2 hp1 hp2 hr1 hr2 hM_pos heq
    interval_cases c1 <;> interval_cases c2 <;>
      simp only [Nat.reduceEqDiff, ↓reduceIte, Prod.mk.injEq] at heq <;>
      (first | omega | exact Prod.ext rfl (by omega))
  have hembB_inj : Set.InjOn embB (S4 : Set (Fin 4 × ℤ)) := by
    rintro ⟨⟨c1, hc1⟩, d1⟩ h1 ⟨⟨c2, hc2⟩, d2⟩ h2 heq
    simp only [Finset.mem_coe, S4, Finset.mem_product, Finset.mem_univ, true_and] at h1 h2
    have hp1 := hDk_props d1 h1
    have hp2 := hDk_props d2 h2
    have hinj1 : vOf d1 = vOf d2 → d1 = d2 := hvOf_inj h1 h2
    dsimp only [embB] at heq
    clear * - hc1 hc2 hp1 hp2 hN_pos hinj1 heq
    interval_cases c1 <;> interval_cases c2 <;>
      simp only [Nat.reduceEqDiff, ↓reduceIte, Prod.mk.injEq] at heq <;>
      (first | omega | exact Prod.ext rfl (hinj1 heq.2) | exact Prod.ext rfl (hinj1 heq.1))
  have hrem_eq : Arem.card = Brem.card := by
    rw [Finset.card_image_of_injOn hembA_inj, Finset.card_image_of_injOn hembB_inj]
  refine ⟨A0 \ Arem, B0 \ Brem, ?_, ?_, ?_⟩
  · have hcA := Finset.card_sdiff_of_subset hArem_sub
    have hcB := Finset.card_sdiff_of_subset hBrem_sub
    have hle : Brem.card ≤ B0.card := Finset.card_le_card hBrem_sub
    omega
  · exact le_trans (Finset.card_le_card Finset.sdiff_subset) (le_of_eq hB0_card)
  · intro ⟨x, y⟩ hg ⟨u, v⟩ hh
    simp only [Finset.mem_sdiff] at hg hh
    have hxyM : x + y ≤ M ∧ -(x + y) ≤ M ∧ y - x ≤ M ∧ -(y - x) ≤ M ∧
        -M ≤ y - x ∧ -M ≤ x + y := by
      have hna : ((x.natAbs + y.natAbs : ℕ) : ℤ) ≤ M :=
        Int.ofNat_le.mpr (Finset.mem_filter.mp hg.1).2
      rw [Int.natCast_add, Int.natCast_natAbs, Int.natCast_natAbs] at hna
      rcases le_total 0 x with hx0 | hx0 <;> rcases le_total 0 y with hy0 | hy0
      · rw [abs_of_nonneg hx0, abs_of_nonneg hy0] at hna
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · rw [abs_of_nonneg hx0, abs_of_nonpos hy0] at hna
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · rw [abs_of_nonpos hx0, abs_of_nonneg hy0] at hna
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · rw [abs_of_nonpos hx0, abs_of_nonpos hy0] at hna
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    have hg_nrem : (x, y) ∉ Arem := hg.2
    have h1s2 : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
      field_simp [sqrt_two_ne_zero]; rw [hsq2]
    -- Rotate by -pi/4: distance^2 = ((u + 1/2) - (x + y)/sqrt2)^2 + ((v + 1/2) - (y - x)/sqrt2)^2
    have hdist_rot :
        planeDist (stdGrid (x, y)) (rotQuarterPiGrid (u, v) + (0, 1 / Real.sqrt 2)) ^ 2 =
        (((u : ℝ) + 1 / 2) - ((x + y : ℤ) : ℝ) / Real.sqrt 2) ^ 2 +
          (((v : ℝ) + 1 / 2) - ((y - x : ℤ) : ℝ) / Real.sqrt 2) ^ 2 := by
      rw [planeDist_sq]
      simp only [stdGrid, rotQuarterPiGrid, Prod.fst_add, Prod.snd_add, add_zero, div_eq_mul_inv,
        show (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 from by simpa only [one_div] using h1s2]
      push_cast
      linear_combination ((1 / 2) * ((u : ℝ) ^ 2 + (v : ℝ) ^ 2 + (u : ℝ) + (v : ℝ) + 1 / 2) -
        (1 / 2) * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2)) * hsq2
    rw [hdist_rot]
    have hgap_strict : minimaxBound ^ 2 - 1 / (2 * ((pellPair k).1 : ℝ)) <
        minimaxBound ^ 2 - (2 + Real.sqrt 2) / 2 * η := by
      have hpp : 0 < (p : ℝ) := by exact_mod_cast (show (0 : ℤ) < p by omega)
      have hcast : ((pellPair k).1 : ℝ) = (p : ℝ) := rfl
      rw [hcast]
      have h1 : (2 + Real.sqrt 2) / 2 * η <
          (2 + Real.sqrt 2) / 2 * (2 / (7 * Real.sqrt 2 * (p : ℝ))) :=
        mul_lt_mul_of_pos_left hη_ub (by positivity)
      have h2 : (2 + Real.sqrt 2) / 2 * (2 / (7 * Real.sqrt 2 * (p : ℝ))) < 1 / (2 * (p : ℝ)) := by
        rw [show (2 + Real.sqrt 2) / 2 * (2 / (7 * Real.sqrt 2 * (p : ℝ))) =
          ((4 + 2 * Real.sqrt 2) / (7 * Real.sqrt 2)) * (1 / (2 * (p : ℝ))) by ring]
        have hlt1 : (4 + 2 * Real.sqrt 2) / (7 * Real.sqrt 2) < 1 :=
          (div_lt_one (by positivity)).mpr (by linarith only [sqrt_two_bounds.1])
        exact mul_lt_of_lt_one_left (by positivity) hlt1
      linarith
    suffices minimaxBound ^ 2 - (2 + Real.sqrt 2) / 2 * η ≤
        (((u : ℝ) + 1 / 2) - ((x + y : ℤ) : ℝ) / Real.sqrt 2) ^ 2 +
          (((v : ℝ) + 1 / 2) - ((y - x : ℤ) : ℝ) / Real.sqrt 2) ^ 2 by linarith
    -- One unified 1D edge helper handles all 4 exterior sides and all 4 removed square-edge sets!
    have hnotA : ∀ (c : Fin 4) (d : ℤ), d ∈ Dk → embA (c, d) ≠ (x, y) := fun c d hd he =>
      hg_nrem (Finset.mem_image.mpr ⟨(c, d), Finset.mem_product.mpr ⟨Finset.mem_univ c, hd⟩, he⟩)
    refine pell_eight_cases hη_pos hη_small hMN_id
      (fun d hd => (Finset.mem_filter.mp hd).2)
      (fun d h1 h2 h3 h4 => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, h3, h4⟩)
      x y u v hxyM (hnotA 0) (hnotA 1) (hnotA 2) (hnotA 3) ?_
    by_cases hB0 : (u, v) ∈ B0
    · left
      have hBrem_mem : (u, v) ∈ Brem := by by_contra hnb; exact hh ⟨hB0, hnb⟩
      rcases Finset.mem_image.mp hBrem_mem with ⟨⟨⟨c, hc⟩, d0⟩, hmem, heq⟩
      refine ⟨d0, (Finset.mem_product.mp hmem).2, ?_⟩
      interval_cases c <;>
        simp only [embB, vOf, Nat.reduceEqDiff, ↓reduceIte, Prod.mk.injEq] at heq <;>
        simp only [heq, and_self, true_or, or_true]
    · right
      simp only [B0, Finset.mem_product, Finset.mem_Icc] at hB0
      omega

private lemma dense_lattice_sum (t : ℝ × ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g0 h0 : ℤ × ℤ,
      planeDist (rotQuarterPiGrid h0 - stdGrid g0) t < ε := by
  have hδ : 0 < ε / 2 := half_pos hε
  obtain ⟨m1, k1, h1⟩ := dense_int_mul_sqrt_two_mod_one
    (-(t.1 + t.2) / Real.sqrt 2) hδ
  obtain ⟨m2, k2, h2⟩ := dense_int_mul_sqrt_two_mod_one
    ((t.1 - t.2) / Real.sqrt 2) hδ
  refine ⟨(m1 - m2, m1 + m2), (-k1, -k2), ?_⟩
  rw [planeDist_lt_iff (le_of_lt hε)]
  set e1 : ℝ := (m1 : ℝ) * Real.sqrt 2 + (k1 : ℝ) - (-(t.1 + t.2) / Real.sqrt 2)
  set e2 : ℝ := (m2 : ℝ) * Real.sqrt 2 + (k2 : ℝ) - ((t.1 - t.2) / Real.sqrt 2)
  have h1s2 : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    field_simp [sqrt_two_ne_zero]; rw [sq_sqrt_two]
  have hrot : ((rotQuarterPiGrid (-k1, -k2) - stdGrid (m1 - m2, m1 + m2)).1 - t.1) ^ 2 +
      ((rotQuarterPiGrid (-k1, -k2) - stdGrid (m1 - m2, m1 + m2)).2 - t.2) ^ 2 =
      e1 ^ 2 + e2 ^ 2 := by
    unfold e1 e2 rotQuarterPiGrid stdGrid
    simp only [Prod.fst_sub, Prod.snd_sub, div_eq_mul_inv, h1s2]
    push_cast
    linear_combination ((1 / 2) * ((k1 : ℝ) ^ 2 + (k2 : ℝ) ^ 2 - t.1 ^ 2 - t.2 ^ 2) -
      ((m1 : ℝ) ^ 2 + (m2 : ℝ) ^ 2) - (m1 : ℝ) * (t.1 + t.2) +
      (m2 : ℝ) * (t.1 - t.2)) * sq_sqrt_two
  rw [hrot]
  have he1 : e1 ^ 2 < (ε / 2) ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hδ])
  have he2 : e2 ^ 2 < (ε / 2) ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hδ])
  have hhalf : (ε / 2) ^ 2 + (ε / 2) ^ 2 < ε ^ 2 := by
    have : 0 < ε ^ 2 := sq_pos_of_pos hε; linarith
  linarith

/-- Sharp universal lower bound for injective maps: for every planar translation `t : R^2`, every
threshold `r < minimaxBound = sqrt 5 * sin (pi / 8)`, and every injection `P : Z^2 -> Z^2`, some
grid point `g` is displaced by strictly more than `r` (OEIS A386241). -/
theorem universal_lower_bound_injective (t : ℝ × ℝ) (r : ℝ) (hr : r < minimaxBound)
    (P : ℤ × ℤ → ℤ × ℤ) (hP : Function.Injective P) :
    ∃ g : ℤ × ℤ, r < planeDist (stdGrid g) (rotQuarterPiGrid (P g) + t) := by
  rcases lt_or_ge r 0 with hrneg | hrnn
  · exact ⟨(0, 0), lt_of_lt_of_le hrneg (planeDist_nonneg _ _)⟩
  set δ : ℝ := (minimaxBound - r) / 2
  have hδ : 0 < δ := by unfold δ; linarith
  have hrδ : 0 < r + δ := by linarith
  have hgap : 0 < minimaxBound ^ 2 - (r + δ) ^ 2 :=
    sub_pos.mpr (pow_lt_pow_left₀ (by unfold δ; linarith) (le_of_lt hrδ) (by norm_num1))
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 1 / (2 * ((pellPair k).1 : ℝ)) < minimaxBound ^ 2 - (r + δ) ^ 2 := by
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / (2 * (minimaxBound ^ 2 - (r + δ) ^ 2)))
    refine ⟨K, ?_⟩
    have hpK : (K : ℝ) < ((pellPair K).1 : ℝ) := by
      have h1 := (pellPair_props K).2.2.2.1
      have h2n : K < 3 ^ (K + 1) := by
        clear hK h1; induction K with
        | zero => omega
        | succ m ihm =>
          have hpos : 1 ≤ 3 ^ (m + 1) := Nat.one_le_pow (m + 1) 3 (by omega)
          have hlt : 3 ^ (m + 1) < 3 * 3 ^ (m + 1) := by
            generalize 3 ^ (m + 1) = x at hpos ⊢; omega
          calc m + 1 ≤ 3 ^ (m + 1) := Nat.succ_le_of_lt ihm
            _ < 3 * 3 ^ (m + 1) := hlt
            _ = 3 ^ (m + 1 + 1) := (pow_succ' 3 (m + 1)).symm
      have h2 : (K : ℤ) < (3 : ℤ) ^ (K + 1) := by exact_mod_cast h2n
      exact_mod_cast lt_of_lt_of_le h2 h1
    have hppos : 0 < ((pellPair K).1 : ℝ) :=
      lt_trans (by positivity) (lt_of_lt_of_le hK (le_of_lt hpK))
    rw [div_lt_iff₀ (by positivity)]
    have hK' := (div_lt_iff₀ (by positivity)).mp hK
    have hmul := mul_lt_mul_of_pos_right hpK (show 0 < 2 * (minimaxBound ^ 2 - (r + δ) ^ 2) by
      positivity)
    linarith
  obtain ⟨A, B, hcard, _, hclear⟩ := nibbled_pell_diamond_finite_lower_bound k
  obtain ⟨g0, h0, hd⟩ := dense_lattice_sum (t - (0, 1 / Real.sqrt 2)) hδ
  let Q : ℤ × ℤ → ℤ × ℤ := fun g => P (g - g0) + h0
  have hQ_inj : Function.Injective Q := fun a b hab => by
    have : P (a - g0) = P (b - g0) := add_right_cancel hab
    exact sub_left_inj.mp (hP this)
  have hex : ∃ g ∈ A, Q g ∉ B := by
    by_contra hall; push Not at hall
    have hsub : A.image Q ⊆ B := Finset.image_subset_iff.mpr hall
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective A hQ_inj] at this
    omega
  rcases hex with ⟨g, hgA, hgB⟩
  refine ⟨g - g0, ?_⟩
  have hbig : r + δ < planeDist (stdGrid g) (rotQuarterPiGrid (Q g) + (0, 1 / Real.sqrt 2)) := by
    have h1 : (r + δ) ^ 2 <
        planeDist (stdGrid g) (rotQuarterPiGrid (Q g) + (0, 1 / Real.sqrt 2)) ^ 2 :=
      lt_trans (by linarith) (hclear g hgA (Q g) hgB)
    exact (sq_lt_sq₀ (le_of_lt hrδ) (planeDist_nonneg _ _)).mp h1
  have hshift : planeDist (stdGrid g) (rotQuarterPiGrid (Q g) + (0, 1 / Real.sqrt 2)) ≤
      planeDist (stdGrid (g - g0)) (rotQuarterPiGrid (P (g - g0)) + t) +
        planeDist (rotQuarterPiGrid h0 - stdGrid g0) (t - (0, 1 / Real.sqrt 2)) := by
    set p1 : ℝ × ℝ := stdGrid g
    set p2 : ℝ × ℝ := stdGrid g + (rotQuarterPiGrid (P (g - g0)) + t - stdGrid (g - g0))
    set p3 : ℝ × ℝ := rotQuarterPiGrid (Q g) + (0, 1 / Real.sqrt 2)
    have htri := planeDist_triangle p1 p2 p3
    have he1 : planeDist p1 p2 =
        planeDist (stdGrid (g - g0)) (rotQuarterPiGrid (P (g - g0)) + t) := by
      unfold planeDist p1 p2
      congr 1; simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]; ring1
    have he2 : planeDist p2 p3 =
        planeDist (rotQuarterPiGrid h0 - stdGrid g0) (t - (0, 1 / Real.sqrt 2)) := by
      have hf1 : p2.1 - p3.1 =
          -((rotQuarterPiGrid h0 - stdGrid g0).1 - (t - ((0 : ℝ), 1 / Real.sqrt 2)).1) := by
        simp only [p2, p3, Q, stdGrid, rotQuarterPiGrid,
          Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub]
        push_cast; ring1
      have hf2 : p2.2 - p3.2 =
          -((rotQuarterPiGrid h0 - stdGrid g0).2 - (t - ((0 : ℝ), 1 / Real.sqrt 2)).2) := by
        simp only [p2, p3, Q, stdGrid, rotQuarterPiGrid,
          Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub]
        push_cast; ring1
      unfold planeDist; rw [hf1, hf2, neg_sq, neg_sq]
    linarith
  linarith

/-- Dual sharp universal lower bound for surjective maps: for every translation `t : R^2`, every
`r < minimaxBound`, and every surjection `P : Z^2 -> Z^2`, some `g` exceeds displacement `r`. -/
theorem universal_lower_bound_surjective (t : ℝ × ℝ) (r : ℝ) (hr : r < minimaxBound)
    (P : ℤ × ℤ → ℤ × ℤ) (hP : Function.Surjective P) :
    ∃ g : ℤ × ℤ, r < planeDist (stdGrid g) (rotQuarterPiGrid (P g) + t) := by
  choose R hR using hP
  have hR_inj : Function.Injective R := fun a b hab => by
    have := congr_arg P hab; rwa [hR, hR] at this
  let t' : ℝ × ℝ := (-(t.1 + t.2) / Real.sqrt 2, (t.1 - t.2) / Real.sqrt 2)
  let R' : ℤ × ℤ → ℤ × ℤ := fun h => ((R h).2, -(R h).1)
  have hR'_inj : Function.Injective R' := fun a b hab => by
    simp only [R', Prod.mk.injEq, neg_inj] at hab
    exact hR_inj (Prod.ext hab.2 hab.1)
  obtain ⟨h, hh⟩ := universal_lower_bound_injective t' r hr R' hR'_inj
  refine ⟨R h, ?_⟩
  rw [hR h]
  have h1s2 : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    field_simp [sqrt_two_ne_zero]; rw [sq_sqrt_two]
  have hiso : planeDist (stdGrid h) (rotQuarterPiGrid (R' h) + t') =
      planeDist (stdGrid (R h)) (rotQuarterPiGrid h + t) := by
    unfold planeDist stdGrid rotQuarterPiGrid R' t'
    congr 1; simp only [Prod.fst_add, Prod.snd_add, Int.cast_neg, div_eq_mul_inv, h1s2]
    linear_combination ((1 / 2) * ((((R h).1 : ℝ) - t.1) ^ 2 + (((R h).2 : ℝ) - t.2) ^ 2 -
      (h.1 : ℝ) ^ 2 - (h.2 : ℝ) ^ 2)) * sq_sqrt_two
  rwa [← hiso]

/-! ### Section 9. Universal All-Translation Attainment and Main Resolution -/

private lemma finite_ball_rotQuarterPiGrid (p t : ℝ × ℝ) (R : ℝ) :
    Set.Finite {h : ℤ × ℤ | planeDist p (rotQuarterPiGrid h + t) ≤ R} := by
  set B : ℤ := max 0 ⌈(|p.1 - t.1| + |p.2 - t.2| + 2 * |R|) * Real.sqrt 2⌉
  apply (Set.finite_Icc (-B) B |>.prod (Set.finite_Icc (-B) B)).subset
  intro ⟨k, m⟩ hkm
  change planeDist p (rotQuarterPiGrid (k, m) + t) ≤ R at hkm
  have hR : 0 ≤ R := le_trans (planeDist_nonneg _ _) hkm
  have hsq := (planeDist_le_iff hR).mp hkm
  simp only [rotQuarterPiGrid, Prod.fst_add, Prod.snd_add] at hsq
  have h1 : |((k : ℝ) - (m : ℝ)) / Real.sqrt 2| ≤ |p.1 - t.1| + R := by
    have : |(p.1 - (((k : ℝ) - (m : ℝ)) / Real.sqrt 2 + t.1))| ≤ R := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hR]
      have hnn := sq_nonneg (p.2 - (((k : ℝ) + (m : ℝ)) / Real.sqrt 2 + t.2))
      exact Real.sqrt_le_sqrt (by linarith)
    rw [abs_le] at this ⊢
    constructor <;> linarith [le_abs_self (p.1 - t.1), neg_le_abs (p.1 - t.1)]
  have h2 : |((k : ℝ) + (m : ℝ)) / Real.sqrt 2| ≤ |p.2 - t.2| + R := by
    have : |(p.2 - (((k : ℝ) + (m : ℝ)) / Real.sqrt 2 + t.2))| ≤ R := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hR]
      have hnn := sq_nonneg (p.1 - (((k : ℝ) - (m : ℝ)) / Real.sqrt 2 + t.1))
      exact Real.sqrt_le_sqrt (by linarith)
    rw [abs_le] at this ⊢
    constructor <;> linarith [le_abs_self (p.2 - t.2), neg_le_abs (p.2 - t.2)]
  rw [abs_div, abs_of_pos sqrt_two_pos, div_le_iff₀ sqrt_two_pos] at h1 h2
  have hceil : (|p.1 - t.1| + |p.2 - t.2| + 2 * R) * Real.sqrt 2 ≤ (B : ℝ) := by
    have h0 : (|p.1 - t.1| + |p.2 - t.2| + 2 * |R|) * Real.sqrt 2 ≤ (B : ℝ) :=
      le_trans (Int.le_ceil _) (by exact_mod_cast le_max_right 0 _)
    rwa [abs_of_nonneg hR] at h0
  have hsum : |(k : ℝ) - (m : ℝ)| + |(k : ℝ) + (m : ℝ)| ≤ (B : ℝ) := by linarith
  have hk : |(k : ℝ)| ≤ (B : ℝ) := by
    rw [abs_le] at h1 h2 ⊢; constructor <;> linarith [abs_nonneg ((k : ℝ) - (m : ℝ)),
      abs_nonneg ((k : ℝ) + (m : ℝ)), le_abs_self ((k : ℝ) - (m : ℝ)),
      neg_le_abs ((k : ℝ) - (m : ℝ)), le_abs_self ((k : ℝ) + (m : ℝ)),
      neg_le_abs ((k : ℝ) + (m : ℝ))]
  have hm : |(m : ℝ)| ≤ (B : ℝ) := by
    rw [abs_le] at h1 h2 ⊢; constructor <;> linarith [abs_nonneg ((k : ℝ) - (m : ℝ)),
      abs_nonneg ((k : ℝ) + (m : ℝ)), le_abs_self ((k : ℝ) - (m : ℝ)),
      neg_le_abs ((k : ℝ) - (m : ℝ)), le_abs_self ((k : ℝ) + (m : ℝ)),
      neg_le_abs ((k : ℝ) + (m : ℝ))]
  have hki : |k| ≤ B := by exact_mod_cast hk
  have hmi : |m| ≤ B := by exact_mod_cast hm
  exact ⟨abs_le.mp hki, abs_le.mp hmi⟩

private lemma finite_ball_stdGrid (q : ℝ × ℝ) (R : ℝ) :
    Set.Finite {g : ℤ × ℤ | planeDist (stdGrid g) q ≤ R} := by
  set B : ℤ := max 0 ⌈|q.1| + |q.2| + |R|⌉
  apply (Set.finite_Icc (-B) B |>.prod (Set.finite_Icc (-B) B)).subset
  intro ⟨i, j⟩ hij
  change planeDist (stdGrid (i, j)) q ≤ R at hij
  have hR : 0 ≤ R := le_trans (planeDist_nonneg _ _) hij
  have hsq := (planeDist_le_iff hR).mp hij
  have hceil : |q.1| + |q.2| + R ≤ (B : ℝ) := by
    rw [← abs_of_nonneg hR]
    exact le_trans (Int.le_ceil _) (by exact_mod_cast le_max_right 0 _)
  have h1 : |(i : ℝ) - q.1| ≤ R := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hR]
    exact Real.sqrt_le_sqrt (by simp only [stdGrid] at hsq; linarith [sq_nonneg ((j : ℝ) - q.2)])
  have h2 : |(j : ℝ) - q.2| ≤ R := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hR]
    exact Real.sqrt_le_sqrt (by simp only [stdGrid] at hsq; linarith [sq_nonneg ((i : ℝ) - q.1)])
  have hi : |(i : ℝ)| ≤ (B : ℝ) := by
    rw [abs_le] at h1 ⊢; constructor <;> linarith [le_abs_self q.1, neg_le_abs q.1, abs_nonneg q.2]
  have hj : |(j : ℝ)| ≤ (B : ℝ) := by
    rw [abs_le] at h2 ⊢; constructor <;> linarith [le_abs_self q.2, neg_le_abs q.2, abs_nonneg q.1]
  have hii : |i| ≤ B := by exact_mod_cast hi
  have hji : |j| ≤ B := by exact_mod_cast hj
  exact ⟨abs_le.mp hii, abs_le.mp hji⟩

private lemma exists_const_subseq_of_finite_range {α : Type*} (f : ℕ → α)
    (I : Set ℕ) (hI : I.Infinite) (hfin : (f '' I).Finite) :
    ∃ (a : α) (J : Set ℕ), J ⊆ I ∧ J.Infinite ∧ ∀ n ∈ J, f n = a := by
  by_contra hnone; push Not at hnone
  have hsub : I ⊆ ⋃ a ∈ f '' I, I ∩ f ⁻¹' {a} := fun n hn =>
    Set.mem_biUnion ⟨n, hn, rfl⟩ ⟨hn, rfl⟩
  have hIfin : I.Finite := (hfin.biUnion fun a _ => by
    by_contra hinf
    exact absurd (fun n (hn : n ∈ I ∩ f ⁻¹' {a}) => hn.2)
      (by push Not; obtain ⟨n, hn, hne⟩ := hnone a (I ∩ f ⁻¹' {a}) Set.inter_subset_left hinf
          exact ⟨n, hn, hne⟩)).subset hsub
  exact hI hIfin

/-- Universal all-translation attainment: for every planar translation `t : R^2`, there exists a
bijection `P : Z^2 -> Z^2` keeping all `planeDist (stdGrid g) (rotQuarterPiGrid (P g) + t)` at most
`minimaxBound = sqrt 5 * sin (pi / 8)` (Jan Fricke, arXiv:1607.07426, Section 1; OEIS A386241). -/
theorem universal_attainment_all_translations (t : ℝ × ℝ) :
    ∃ P : ℤ × ℤ → ℤ × ℤ, Function.Bijective P ∧
      ∀ g : ℤ × ℤ, planeDist (stdGrid g) (rotQuarterPiGrid (P g) + t) ≤ minimaxBound := by
  have hstd := stdRepairedBijection_strict_upper_bound
  have happrox : ∀ n : ℕ, ∃ Pn : ℤ × ℤ → ℤ × ℤ, Function.Bijective Pn ∧
      ∀ g : ℤ × ℤ, planeDist (stdGrid g) (rotQuarterPiGrid (Pn g) + t) ≤
        minimaxBound + 1 / ((n : ℝ) + 1) := by
    intro n
    have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨g0, h0, hd⟩ := dense_lattice_sum t hε
    let Pn : ℤ × ℤ → ℤ × ℤ := fun g => stdRepairedBijection (g + g0) - h0
    have hbij : Function.Bijective Pn := by
      refine ⟨fun a b hab => ?_, fun h => ?_⟩
      · have : stdRepairedBijection (a + g0) = stdRepairedBijection (b + g0) :=
          sub_left_inj.mp hab
        exact add_right_cancel (hstd.1.1 this)
      · obtain ⟨w, hw⟩ := hstd.1.2 (h + h0)
        exact ⟨w - g0, by simp only [Pn, sub_add_cancel, hw, add_sub_cancel_right]⟩
    refine ⟨Pn, hbij, fun g => ?_⟩
    set q0 : ℝ × ℝ := stdGrid g +
      (rotQuarterPiGrid (stdRepairedBijection (g + g0)) - stdGrid (g + g0))
    have htri := planeDist_triangle (stdGrid g) q0 (rotQuarterPiGrid (Pn g) + t)
    have h1 : planeDist (stdGrid g) q0 =
        planeDist (stdGrid (g + g0)) (rotQuarterPiGrid (stdRepairedBijection (g + g0))) := by
      unfold planeDist q0
      congr 1; simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]; ring1
    have h2 : planeDist q0 (rotQuarterPiGrid (Pn g) + t) =
        planeDist (rotQuarterPiGrid h0 - stdGrid g0) t := by
      unfold planeDist q0 Pn stdGrid rotQuarterPiGrid
      congr 1; simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
      push_cast; simp only [div_eq_mul_inv]; ring1
    linarith [hstd.2.2.2 (g + g0)]
  choose Pseq hPseq using happrox
  choose Qseq hQseq using fun n h => (hPseq n).1.2 h
  -- Diagonal compactness over countable sum (Z x Z) ⊕ (Z x Z)
  obtain ⟨enum, henum⟩ := exists_surjective_nat ((ℤ × ℤ) ⊕ (ℤ × ℤ))
  have step : ∀ (k : ℕ) (I : Set ℕ), I.Infinite →
      ∃ (v : ℤ × ℤ) (J : Set ℕ), J ⊆ I ∧ J.Infinite ∧
        ∀ n ∈ J, (Sum.elim (fun g => Pseq n g) (fun h => Qseq n h) (enum k)) = v := by
    intro k I hI
    cases hk : enum k with
    | inl g =>
      have hfin : ((fun n => Pseq n g) '' I).Finite :=
        (finite_ball_rotQuarterPiGrid (stdGrid g) t (minimaxBound + 1)).subset (by
          rintro _ ⟨n, _, rfl⟩
          have h1n : 1 / ((n : ℝ) + 1) ≤ 1 :=
            div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
          exact le_trans ((hPseq n).2 g) (by linarith))
      simpa only [Sum.elim_inl] using exists_const_subseq_of_finite_range _ I hI hfin
    | inr h =>
      have hfin : ((fun n => Qseq n h) '' I).Finite :=
        (finite_ball_stdGrid (rotQuarterPiGrid h + t) (minimaxBound + 1)).subset (by
          rintro _ ⟨n, _, rfl⟩
          have h1n : 1 / ((n : ℝ) + 1) ≤ 1 :=
            div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
          have := (hPseq n).2 (Qseq n h)
          rw [hQseq n h] at this
          exact le_trans this (by linarith))
      simpa only [Sum.elim_inr] using exists_const_subseq_of_finite_range _ I hI hfin
  choose nextVal nextSet hnext using step
  let chain : ℕ → {I : Set ℕ // I.Infinite} :=
    Nat.rec ⟨Set.univ, Set.infinite_univ⟩ (fun k ih =>
      ⟨nextSet k ih.1 ih.2, (hnext k ih.1 ih.2).2.1⟩)
  have hchain_mono : ∀ {a b : ℕ}, a ≤ b → (chain b).1 ⊆ (chain a).1 := by
    intro a b hab
    induction hab with
    | refl => exact Set.Subset.rfl
    | @step m _ ihm => exact Set.Subset.trans (hnext m (chain m).1 (chain m).2).1 ihm
  have hchain_val : ∀ k n : ℕ, n ∈ (chain (k + 1)).1 →
      Sum.elim (fun g => Pseq n g) (fun h => Qseq n h) (enum k) =
        nextVal k (chain k).1 (chain k).2 :=
    fun k n hn => (hnext k (chain k).1 (chain k).2).2.2 n hn
  choose kG hkG using fun g : ℤ × ℤ => henum (Sum.inl g)
  choose kH hkH using fun h : ℤ × ℤ => henum (Sum.inr h)
  let P : ℤ × ℤ → ℤ × ℤ := fun g => nextVal (kG g) (chain (kG g)).1 (chain (kG g)).2
  let Q : ℤ × ℤ → ℤ × ℤ := fun h => nextVal (kH h) (chain (kH h)).1 (chain (kH h)).2
  have hP_at : ∀ g n, n ∈ (chain (kG g + 1)).1 → Pseq n g = P g := by
    intro g n hn
    have := hchain_val (kG g) n hn
    rwa [hkG g, Sum.elim_inl] at this
  have hQ_at : ∀ h n, n ∈ (chain (kH h + 1)).1 → Qseq n h = Q h := by
    intro h n hn
    have := hchain_val (kH h) n hn
    rwa [hkH h, Sum.elim_inr] at this
  refine ⟨P, ⟨fun g1 g2 heq => ?_, fun h => ⟨Q h, ?_⟩⟩, fun g => ?_⟩
  · set K : ℕ := max (kG g1 + 1) (kG g2 + 1)
    obtain ⟨n, hn⟩ := (chain K).2.nonempty
    have h1 := hP_at g1 n (hchain_mono (le_max_left _ _) hn)
    have h2 := hP_at g2 n (hchain_mono (le_max_right _ _) hn)
    exact (hPseq n).1.1 (by rw [h1, h2, heq])
  · set K : ℕ := max (kH h + 1) (kG (Q h) + 1)
    obtain ⟨n, hn⟩ := (chain K).2.nonempty
    have h1 := hQ_at h n (hchain_mono (le_max_left _ _) hn)
    have h2 := hP_at (Q h) n (hchain_mono (le_max_right _ _) hn)
    rw [← h2, ← h1, hQseq n h]
  · by_contra hgt; push Not at hgt
    set ε : ℝ := planeDist (stdGrid g) (rotQuarterPiGrid (P g) + t) - minimaxBound
    have hε : 0 < ε := by unfold ε; linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    obtain ⟨n, hn, hnN⟩ := ((chain (kG g + 1)).2.sdiff (Set.finite_lt_nat N)).nonempty
    have hnge : N ≤ n := not_lt.mp hnN
    have hPn := hP_at g n hn
    have hbd := (hPseq n).2 g
    rw [hPn] at hbd
    have hlt : 1 / ((n : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have hN' := (div_lt_iff₀ hε).mp hN
      have hNn : (N : ℝ) < (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnge
        linarith
      linarith [mul_lt_mul_of_pos_right hNn hε]
    linarith

/-- For every planar translation `t : R^2`, `minimaxBound = sqrt 5 * sin (pi / 8)` is the exact
attained minimum (and infimum) of `matchingThresholds rotQuarterPiGrid t` (OEIS A307110, A307731,
A386241; Jan Fricke, arXiv:1607.07426, Section 1). -/
theorem isLeast_matchingThresholds_rotQuarterPiGrid (t : ℝ × ℝ) :
    IsLeast (matchingThresholds rotQuarterPiGrid t) minimaxBound ∧
    sInf (matchingThresholds rotQuarterPiGrid t) = minimaxBound := by
  have hL : IsLeast (matchingThresholds rotQuarterPiGrid t) minimaxBound := by
    refine ⟨universal_attainment_all_translations t, fun r ⟨P, hP, hbd⟩ => ?_⟩
    by_contra hlt
    obtain ⟨g, hg⟩ := universal_lower_bound_injective t r (not_le.mp hlt) P hP.1
    linarith [hbd g]
  exact ⟨hL, hL.csInf_eq⟩

/-- Complete resolution of the Nagel-Pfoertner-Rosenthal rotated-grid minimax matching conjecture
(OEIS A307110, A307731, A386241; Jan Fricke, arXiv:1607.07426, Section 1). -/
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
        ∃ g : ℤ × ℤ, r < planeDist (stdGrid g) (rotQuarterPiGrid (P g) + t)) :=
  ⟨universal_attainment_all_translations,
   ⟨stdRepairedBijection, stdRepairedBijection_strict_upper_bound.1,
    stdRepairedBijection_strict_upper_bound.2.1,
    stdRepairedBijection_strict_upper_bound.2.2.2⟩,
   fun t r hr P hP => universal_lower_bound_injective t r hr P hP.1⟩

/-! ### Section 10. Translation-Sensitivity Dichotomy for Rational Pythagorean Rotation -/

/-- Rational-rotation translation-sensitivity dichotomy (contrasting with `rotQuarterPiGrid`,
Jan Fricke, arXiv:1607.07426, Section 1): for the Pythagorean rotation `pythagoreanGrid` by
`arcsin (4 / 5)`, the exact attained minimax distance equals `sqrt 5 / 5` at `t = (0, 0)` and
`sqrt 2 / 2` at `t = (1 / 2, 1 / 2)`, so `sInf` strictly changes under translation. -/
theorem pythagoreanGrid_translation_sensitivity :
    IsLeast (matchingThresholds pythagoreanGrid (0, 0)) (Real.sqrt 5 / 5) ∧
    IsLeast (matchingThresholds pythagoreanGrid (1 / 2, 1 / 2)) (Real.sqrt 2 / 2) ∧
    sInf (matchingThresholds pythagoreanGrid (0, 0)) <
      sInf (matchingThresholds pythagoreanGrid (1 / 2, 1 / 2)) := by
  -- Helper packaging the index-5 sublattice L = Z*(2, 1) + Z*(-1, 2) properly
  have emod5_toNat_lt : ∀ z : ℤ, (z % 5).toNat < 5 := fun z => by
    have := Int.emod_nonneg z (by norm_num : (5 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos z (by norm_num : (0 : ℤ) < 5)
    omega
  let liftBij : (Fin 5 → ℤ × ℤ) → ℤ × ℤ → ℤ × ℤ := fun f g =>
    let r : ℤ := (g.1 - 2 * g.2) % 5
    let i0 : ℤ := g.1 - r
    let a : ℤ := (2 * i0 + g.2) / 5
    let b : ℤ := (2 * g.2 - i0) / 5
    let base := f ⟨r.toNat, emod5_toNat_lt (g.1 - 2 * g.2)⟩
    (2 * a + b + base.1, -a + 2 * b + base.2)
  have hlift_bij : ∀ f : Fin 5 → ℤ × ℤ,
      (∀ s : Fin 5, ∃ r : Fin 5, ((f r).1 + 2 * (f r).2) % 5 = (s.1 : ℤ)) →
      Function.Bijective (liftBij f) := by
    intro f hsurj
    let resMap : Fin 5 → Fin 5 := fun r =>
      ⟨(((f r).1 + 2 * (f r).2) % 5).toNat, emod5_toNat_lt ((f r).1 + 2 * (f r).2)⟩
    have hrm_surj : Function.Surjective resMap := fun s => by
      obtain ⟨r, hr⟩ := hsurj s
      exact ⟨r, Fin.ext (by simp only [resMap]; omega)⟩
    have hrm_inj : Function.Injective resMap := Finite.injective_iff_surjective.mpr hrm_surj
    refine ⟨fun ⟨i1, j1⟩ ⟨i2, j2⟩ heq => ?_, fun ⟨k, m⟩ => ?_⟩
    · simp only [liftBij, Prod.mk.injEq] at heq
      set r1 : Fin 5 := ⟨((i1 - 2 * j1) % 5).toNat, emod5_toNat_lt (i1 - 2 * j1)⟩
      set r2 : Fin 5 := ⟨((i2 - 2 * j2) % 5).toNat, emod5_toNat_lt (i2 - 2 * j2)⟩
      have hmod : resMap r1 = resMap r2 := by
        apply Fin.ext; simp only [resMap]
        have : ((f r1).1 + 2 * (f r1).2) % 5 = ((f r2).1 + 2 * (f r2).2) % 5 := by omega
        omega
      have hr12 : r1 = r2 := hrm_inj hmod
      have hrem : (i1 - 2 * j1) % 5 = (i2 - 2 * j2) % 5 := by
        have := congr_arg Fin.val hr12
        have h1 := Int.emod_nonneg (i1 - 2 * j1) (by norm_num : (5 : ℤ) ≠ 0)
        have h2 := Int.emod_nonneg (i2 - 2 * j2) (by norm_num : (5 : ℤ) ≠ 0)
        simp only [r1, r2] at this; omega
      change (2 * _ + _ + (f r1).1 = 2 * _ + _ + (f r2).1) ∧
        (-_ + 2 * _ + (f r1).2 = -_ + 2 * _ + (f r2).2) at heq
      rw [hr12] at heq
      ext <;> simp only <;> omega
    · set s : Fin 5 := ⟨((k + 2 * m) % 5).toNat, emod5_toNat_lt (k + 2 * m)⟩
      obtain ⟨r, hr⟩ := hsurj s
      have hrs : ((f r).1 + 2 * (f r).2) % 5 = (k + 2 * m) % 5 := by
        have := Int.emod_nonneg (k + 2 * m) (by norm_num : (5 : ℤ) ≠ 0)
        simp only [s] at hr; omega
      set a : ℤ := (2 * (k - (f r).1) - (m - (f r).2)) / 5
      set b : ℤ := ((k - (f r).1) + 2 * (m - (f r).2)) / 5
      refine ⟨(2 * a - b + (r.1 : ℤ), a + 2 * b), ?_⟩
      have hr5 := r.2
      have hrem : (2 * a - b + (r.1 : ℤ) - 2 * (a + 2 * b)) % 5 = (r.1 : ℤ) := by omega
      have hfin : (⟨((2 * a - b + (r.1 : ℤ) - 2 * (a + 2 * b)) % 5).toNat,
          emod5_toNat_lt (2 * a - b + (r.1 : ℤ) - 2 * (a + 2 * b))⟩ : Fin 5) = r :=
        Fin.ext (by simp only [hrem]; omega)
      simp only [liftBij]
      rw [hfin, hrem]
      ext <;> simp only <;> omega
  have hlift_dist : ∀ (f : Fin 5 → ℤ × ℤ) (t : ℝ × ℝ) (g : ℤ × ℤ),
      ∃ r : Fin 5,
        planeDist (stdGrid g) (pythagoreanGrid (liftBij f g) + t) =
          planeDist (stdGrid ((r.1 : ℤ), 0)) (pythagoreanGrid (f r) + t) := by
    intro f t ⟨i, j⟩
    set rz : ℤ := (i - 2 * j) % 5
    have hrz0 : 0 ≤ rz := Int.emod_nonneg _ (by norm_num1)
    have hrz5 : rz < 5 := Int.emod_lt_of_pos _ (by norm_num1)
    set r : Fin 5 := ⟨rz.toNat, emod5_toNat_lt (i - 2 * j)⟩
    refine ⟨r, ?_⟩
    set i0 : ℤ := i - rz
    set a : ℤ := (2 * i0 + j) / 5
    set b : ℤ := (2 * j - i0) / 5
    have hi : i = 2 * a - b + (r.1 : ℤ) := by
      have hr_eq : (r.1 : ℤ) = rz := Int.toNat_of_nonneg hrz0
      rw [hr_eq]; omega
    have hj : j = a + 2 * b := by omega
    have hl : liftBij f (i, j) = (2 * a + b + (f r).1, -a + 2 * b + (f r).2) := rfl
    rw [hl]
    simp only [planeDist, stdGrid, pythagoreanGrid, Prod.fst_add, Prod.snd_add]
    congr 1; rw [hi, hj]; push_cast; ring1
  have hL0 : IsLeast (matchingThresholds pythagoreanGrid (0, 0)) (Real.sqrt 5 / 5) := by
    let f0 : Fin 5 → ℤ × ℤ := fun r =>
      if r.1 = 0 then (0, 0) else if r.1 = 1 then (1, -1)
      else if r.1 = 2 then (1, -2) else if r.1 = 3 then (2, -2) else (2, -3)
    refine ⟨⟨liftBij f0, hlift_bij f0 (by
      intro ⟨s, hs⟩; interval_cases s
      · exact ⟨0, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨1, rfl⟩), fun g => ?_⟩, fun r ⟨P, _, hbd⟩ => ?_⟩
    · obtain ⟨⟨c, hc⟩, heq⟩ := hlift_dist f0 (0, 0) g
      rw [heq, planeDist_le_iff (by positivity), div_pow, Real.sq_sqrt (by norm_num1)]
      interval_cases c <;>
        (simp only [f0, stdGrid, pythagoreanGrid, Nat.reduceEqDiff, ↓reduceIte,
          Prod.fst_add, Prod.snd_add]; norm_num)
    · have h10 := hbd (1, 0)
      have hr0 : 0 ≤ r := le_trans (planeDist_nonneg _ _) h10
      have hsq := (planeDist_le_iff hr0).mp h10
      set k : ℤ := (P (1, 0)).1
      set m : ℤ := (P (1, 0)).2
      have hint : 5 ≤ (5 - (3 * k - 4 * m)) ^ 2 + (4 * k + 3 * m) ^ 2 := by
        have hid : (5 - (3 * k - 4 * m)) ^ 2 + (4 * k + 3 * m) ^ 2 =
            25 * (k ^ 2 + m ^ 2 - 1) - 30 * k + 40 * m + 50 := by ring1
        by_contra hlt
        have h0 : (5 - (3 * k - 4 * m)) ^ 2 + (4 * k + 3 * m) ^ 2 = 0 := by
          have : ((5 - (3 * k - 4 * m)) ^ 2 + (4 * k + 3 * m) ^ 2) % 5 = 0 := by omega
          have : 0 ≤ (5 - (3 * k - 4 * m)) ^ 2 + (4 * k + 3 * m) ^ 2 := by positivity
          omega
        have hk1 : 3 * k - 4 * m = 5 := by
          have : (5 - (3 * k - 4 * m)) ^ 2 = 0 := by
            linarith [sq_nonneg (5 - (3 * k - 4 * m)), sq_nonneg (4 * k + 3 * m)]
          linarith [sq_eq_zero_iff.mp this]
        have hm1 : 4 * k + 3 * m = 0 := by
          have : (4 * k + 3 * m) ^ 2 = 0 := by
            linarith [sq_nonneg (5 - (3 * k - 4 * m)), sq_nonneg (4 * k + 3 * m)]
          exact sq_eq_zero_iff.mp this
        omega
      have hreal : (1 : ℝ) / 5 ≤ r ^ 2 := by
        simp only [stdGrid, pythagoreanGrid, Prod.fst_add, Prod.snd_add, add_zero] at hsq
        have hcast : (5 : ℝ) ≤ ((5 : ℝ) - (3 * (k : ℝ) - 4 * (m : ℝ))) ^ 2 +
            (4 * (k : ℝ) + 3 * (m : ℝ)) ^ 2 := by exact_mod_cast hint
        linarith
      exact (sq_le_sq₀ (by positivity) hr0).mp
        (by rw [div_pow, Real.sq_sqrt (by norm_num1)]; linarith)
  have hL1 : IsLeast (matchingThresholds pythagoreanGrid (1 / 2, 1 / 2)) (Real.sqrt 2 / 2) := by
    let f1' : Fin 5 → ℤ × ℤ := fun r =>
      if r.1 = 0 then (0, 0) else if r.1 = 1 then (0, -1)
      else if r.1 = 2 then (1, -1) else if r.1 = 3 then (1, -2) else (2, -3)
    refine ⟨⟨liftBij f1', hlift_bij f1' (by
      intro ⟨s, hs⟩; interval_cases s
      · exact ⟨0, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩), fun g => ?_⟩, fun r ⟨P, _, hbd⟩ => ?_⟩
    · obtain ⟨⟨c, hc⟩, heq⟩ := hlift_dist f1' (1 / 2, 1 / 2) g
      rw [heq, planeDist_le_iff (by positivity), div_pow, sq_sqrt_two]
      interval_cases c <;>
        (simp only [f1', stdGrid, pythagoreanGrid, Nat.reduceEqDiff, ↓reduceIte,
          Prod.fst_add, Prod.snd_add]; push_cast; norm_num)
    · have h20 := hbd (2, 0)
      have hr0 : 0 ≤ r := le_trans (planeDist_nonneg _ _) h20
      have hsq := (planeDist_le_iff hr0).mp h20
      set k : ℤ := (P (2, 0)).1
      set m : ℤ := (P (2, 0)).2
      have odd_sq : ∀ z : ℤ, z % 2 ≠ 0 → 1 ≤ z ^ 2 := fun z hz => by
        have : 1 ≤ |z| := le_abs.mpr (by omega)
        simpa only [one_pow, sq_abs] using pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 1) this 2
      have hint : 50 ≤ (6 * k - 8 * m - 15) ^ 2 + (8 * k + 6 * m + 5) ^ 2 := by
        have hid : (6 * k - 8 * m - 15) ^ 2 + (8 * k + 6 * m + 5) ^ 2 =
            25 * ((2 * k - 1) ^ 2 + (2 * m + 3) ^ 2) := by ring1
        have hk1 : 1 ≤ (2 * k - 1) ^ 2 := odd_sq _ (by omega)
        have hm1 : 1 ≤ (2 * m + 3) ^ 2 := odd_sq _ (by omega)
        linarith
      have hreal : (1 : ℝ) / 2 ≤ r ^ 2 := by
        simp only [stdGrid, pythagoreanGrid, Prod.fst_add, Prod.snd_add] at hsq
        have hcast : (50 : ℝ) ≤ (6 * (k : ℝ) - 8 * (m : ℝ) - 15) ^ 2 +
            (8 * (k : ℝ) + 6 * (m : ℝ) + 5) ^ 2 := by exact_mod_cast hint
        linarith
      exact (sq_le_sq₀ (by positivity) hr0).mp (by rw [div_pow, sq_sqrt_two]; linarith)
  refine ⟨hL0, hL1, ?_⟩
  rw [hL0.csInf_eq, hL1.csInf_eq]
  linarith [sqrt_two_bounds.1, sqrt_five_bounds.2]

end OeisA307110

end
