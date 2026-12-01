import Mathlib

/-!
# Absolute convergence of the tangent series

The mathematical target is Math.SE 470527. The comparison proof of vengy
(https://math.stackexchange.com/a/5151538) uses a generalized Flint–Hills
series. Here we estimate signed distances to odd multiples of π/2 directly.
The arithmetic input is from OpenAI's PiExponent development, revision
3344da59991ed94f9ba711217b29c1d760badfa6. No Left to Solve reduction is used.
-/

open Filter Finset
open scoped BigOperators Topology

namespace TangentSeries

noncomputable section

private def poleIndex (n : ℕ) : ℕ := ⌊(n : ℝ) / Real.pi⌋₊
private def oddIndex (n : ℕ) : ℕ := 2 * poleIndex n + 1
private def error (n : ℕ) : ℝ := 2 * (n : ℝ) - (oddIndex n : ℝ) * Real.pi

private lemma error_abs_le_pi (n : ℕ) : |error n| ≤ Real.pi := by
  have hp := Real.pi_pos
  have hn : 0 ≤ (n : ℝ) / Real.pi := by positivity
  have h₁ := (le_div_iff₀ hp).mp (Nat.floor_le hn)
  have h₂ := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one ((n : ℝ) / Real.pi))
  unfold error oddIndex poleIndex
  push_cast
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma tan_mul_error (n : ℕ) : |Real.tan n| * |error n| ≤ Real.pi := by
  have hd : |error n / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [error_abs_le_pi n]
  have hid : error n / 2 =
      ((n : ℝ) - Real.pi / 2) - (poleIndex n : ℝ) * Real.pi := by
    unfold error oddIndex
    push_cast
    ring
  have hsin : |Real.sin (error n / 2)| = |Real.cos n| := by
    rw [hid, Real.sin_sub_nat_mul_pi, Real.sin_sub_pi_div_two,
      abs_mul, abs_pow, abs_neg, abs_neg, abs_one, one_pow, one_mul]
  have h := Real.mul_abs_le_abs_sin hd
  rw [hsin, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  have h' : |error n| ≤ Real.pi * |Real.cos n| := by
    have hp := Real.pi_pos
    have hh := mul_le_mul_of_nonneg_left h hp.le
    field_simp [hp.ne'] at hh
    nlinarith
  rw [Real.tan_eq_sin_div_cos, abs_div]
  by_cases hz : |Real.cos n| = 0
  · simp [hz, Real.pi_pos.le]
  · have hc : 0 < |Real.cos n| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hz)
    rw [div_mul_eq_mul_div, div_le_iff₀ hc]
    calc
      |Real.sin n| * |error n| ≤ 1 * |error n| :=
        mul_le_mul_of_nonneg_right (abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩)
          (abs_nonneg _)
      _ ≤ Real.pi * |Real.cos n| := by simpa using h'


/-- The power governing spacing at irrationality exponent 5/2. -/
def scale (x : ℝ) : ℝ := x ^ (3 / 2 : ℝ)

private lemma scale_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    scale x ≤ scale y := Real.rpow_le_rpow hx hxy (by norm_num)

private lemma scale_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    scale (x * y) = scale x * scale y := Real.mul_rpow hx hy

private lemma scale_pos {x : ℝ} (hx : 0 < x) : 0 < scale x :=
  Real.rpow_pos_of_pos hx _

/-- A uniform arithmetic bound for all positive denominators and integer numerators. -/
def ArithmeticInput (c : ℝ) : Prop :=
  ∀ (b : ℕ), 0 < b → ∀ a : ℤ, c ≤ |(b : ℝ) * Real.pi - (a : ℝ)| * scale b

private lemma odd_mono {m n : ℕ} (h : m ≤ n) : oddIndex m ≤ oddIndex n := by
  have h' : (m : ℝ) / Real.pi ≤ n / Real.pi :=
    div_le_div_of_nonneg_right (by exact_mod_cast h) Real.pi_pos.le
  have : poleIndex m ≤ poleIndex n := Nat.floor_mono h'
  unfold oddIndex
  omega

private lemma odd_le (n : ℕ) (hn : 0 < n) : (oddIndex n : ℝ) ≤ 4 * n := by
  have hp := Real.pi_gt_three
  have h := (abs_le.mp (error_abs_le_pi n)).1
  unfold error at h
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  by_contra! hbad
  nlinarith [mul_nonneg (sub_nonneg.mpr hbad.le) Real.pi_pos.le,
    mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr hp.le)]

private lemma odd_gap {m n : ℕ} (hmn : m < n) :
    ((oddIndex n - oddIndex m : ℕ) : ℝ) ≤ 4 * ((n - m : ℕ) : ℝ) := by
  rw [Nat.cast_sub (odd_mono hmn.le), Nat.cast_sub hmn.le]
  have h₁ := (abs_le.mp (error_abs_le_pi n)).1
  have h₂ := (abs_le.mp (error_abs_le_pi m)).2
  unfold error at h₁ h₂
  have hg : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
  have hp := Real.pi_gt_three
  by_contra! hbad
  nlinarith [mul_nonneg (sub_nonneg.mpr hbad.le) Real.pi_pos.le,
    mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr Real.pi_gt_three.le)]

private lemma error_single {c : ℝ} (har : ArithmeticInput c) (n : ℕ) (hn : 0 < n) :
    c ≤ |error n| * (scale 4 * scale n) := by
  have h := har (oddIndex n) (by simp [oddIndex]) ((2 : ℤ) * n)
  push_cast at h
  rw [abs_sub_comm] at h
  have hscale := scale_mono (Nat.cast_nonneg (oddIndex n)) (odd_le n hn)
  rw [scale_mul (by norm_num) (Nat.cast_nonneg n)] at hscale
  exact h.trans (mul_le_mul_of_nonneg_left hscale (abs_nonneg _))

private lemma error_pair {c : ℝ} (hc : c ≤ 1) (har : ArithmeticInput c)
    {m n : ℕ} (hmn : m < n) :
    c ≤ |error n - error m| * (scale 4 * scale (n - m : ℕ)) := by
  have hgap : 0 < n - m := Nat.sub_pos_of_lt hmn
  have hd : (1 : ℝ) ≤ ((n - m : ℕ) : ℝ) := by exact_mod_cast hgap
  have hm := odd_mono hmn.le
  by_cases he : oddIndex m = oddIndex n
  · have heq : error n - error m = 2 * ((n - m : ℕ) : ℝ) := by
      unfold error
      rw [he, Nat.cast_sub hmn.le]
      ring
    rw [heq, abs_of_nonneg (by positivity)]
    have h₁ : 1 ≤ scale 4 := by simpa [scale] using
      (scale_mono (x := 1) (y := 4) (by norm_num) (by norm_num))
    have h₂ : 1 ≤ scale ((n - m : ℕ) : ℝ) := by simpa [scale] using
      (scale_mono (by norm_num : (0 : ℝ) ≤ 1) hd)
    exact hc.trans (one_le_mul_of_one_le_of_one_le (by linarith)
      (one_le_mul_of_one_le_of_one_le h₁ h₂))
  · have hb := Nat.sub_pos_of_lt (lt_of_le_of_ne hm he)
    have h := har (oddIndex n - oddIndex m) hb ((2 : ℤ) * (n - m : ℕ))
    have heq : ((oddIndex n - oddIndex m : ℕ) : ℝ) * Real.pi -
        (((2 : ℤ) * (n - m : ℕ) : ℤ) : ℝ) = -(error n - error m) := by
      unfold error
      push_cast
      rw [Nat.cast_sub hm, Nat.cast_sub hmn.le]
      ring
    rw [heq, abs_neg] at h
    have hs := scale_mono (Nat.cast_nonneg _) (odd_gap hmn)
    rw [scale_mul (by norm_num) (Nat.cast_nonneg _)] at hs
    exact h.trans (mul_le_mul_of_nonneg_left hs (abs_nonneg _))

/-- Individual and pairwise bounds for the heights at integer arguments. -/
private lemma height_bounds {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1)
    (har : ArithmeticInput c) :
    ∃ D : ℝ, 0 < D ∧
      (∀ n : ℕ, 0 < n → |Real.tan n| ≤ D * scale n) ∧
      ∀ m n : ℕ, m < n →
        min |Real.tan m| |Real.tan n| ≤ D * scale (n - m : ℕ) := by
  refine ⟨2 * Real.pi * scale 4 / c,
    div_pos (mul_pos (by positivity) (scale_pos (by norm_num))) hc, ?_, ?_⟩
  · intro n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hs := error_single har n hn
    have hmul := mul_le_mul_of_nonneg_left hs (abs_nonneg (Real.tan n))
    have hp := mul_le_mul_of_nonneg_right (tan_mul_error n)
      (mul_nonneg (scale_pos (by norm_num : (0 : ℝ) < 4)).le
        (scale_pos hnR).le)
    field_simp [hc.ne']
    nlinarith [mul_nonneg Real.pi_pos.le (mul_nonneg
      (scale_pos (by norm_num : (0 : ℝ) < 4)).le (scale_pos hnR).le)]
  · intro m n hmn
    let v := min |Real.tan m| |Real.tan n|
    have hv : 0 ≤ v := le_min (abs_nonneg _) (abs_nonneg _)
    have hm : v * |error m| ≤ Real.pi :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)).trans (tan_mul_error m)
    have hn : v * |error n| ≤ Real.pi :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)).trans (tan_mul_error n)
    have ht := mul_le_mul_of_nonneg_left (abs_sub (error n) (error m)) hv
    have hcost : v * |error n - error m| ≤ 2 * Real.pi := by nlinarith
    have hs := mul_le_mul_of_nonneg_left (error_pair hc₁ har hmn) hv
    have hd : (0 : ℝ) < ((n - m : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hmn
    have hp := mul_le_mul_of_nonneg_right hcost (mul_nonneg
      (scale_pos (by norm_num : (0 : ℝ) < 4)).le (scale_pos hd).le)
    change v ≤ _
    field_simp [hc.ne']
    nlinarith

/-- Among t ≥ 2 indices in [N,2N) there are two with gap at most 2N/t. -/
private lemma close_indices (N : ℕ) (s : Finset ℕ) (hs : s ⊆ Ico N (2 * N))
    (ht : 2 ≤ s.card) :
    ∃ m ∈ s, ∃ n ∈ s, m < n ∧ ((n : ℝ) - m) * (s.card : ℝ) ≤ 2 * N := by
  let p := s.orderEmbOfFin rfl
  have hmem (i : Fin s.card) : p i ∈ s := s.orderEmbOfFin_mem rfl i
  by_contra! hbad
  have lower : ∀ j (hj : j < s.card),
      (2 * (N : ℝ)) * j ≤ ((p ⟨j, hj⟩ : ℝ) - N) * s.card := by
    intro j
    induction j with
    | zero =>
      intro hj
      have hh := (mem_Ico.mp (hs (hmem ⟨0, hj⟩))).1
      have hx : (N : ℝ) ≤ p ⟨0, hj⟩ := by exact_mod_cast hh
      simpa using mul_nonneg (sub_nonneg.mpr hx) (Nat.cast_nonneg s.card)
    | succ j ih =>
      intro hj
      have hj' : j < s.card := by omega
      let i : Fin s.card := ⟨j, hj'⟩
      let i' : Fin s.card := ⟨j + 1, hj⟩
      have hlt : p i < p i' := p.strictMono (show i < i' from Nat.lt_succ_self _)
      have hstep := hbad (p i) (hmem i) (p i') (hmem i') hlt
      have hprev := ih hj'
      change 2 * (N : ℝ) * (j : ℝ) ≤ ((p i : ℝ) - N) * s.card at hprev
      change 2 * (N : ℝ) * ((j + 1 : ℕ) : ℝ) ≤ ((p i' : ℝ) - N) * s.card
      push_cast
      nlinarith
  let last : Fin s.card := ⟨s.card - 1, by omega⟩
  have hlast := lower last.val last.isLt
  change 2 * (N : ℝ) * ((s.card - 1 : ℕ) : ℝ) ≤ ((p last : ℝ) - N) * s.card at hlast
  rw [Nat.cast_sub (by omega : 1 ≤ s.card), Nat.cast_one] at hlast
  have hhi : (p last : ℝ) < 2 * N := by exact_mod_cast (mem_Ico.mp (hs (hmem last))).2
  have hsize : (2 : ℝ) ≤ s.card := by exact_mod_cast ht
  nlinarith [mul_pos (sub_pos.mpr hhi) (show (0 : ℝ) < s.card by linarith),
    mul_nonneg (Nat.cast_nonneg N) (sub_nonneg.mpr hsize)]

private def height (n : ℕ) : ℝ := |Real.tan n|

/-- Remove one of the closest pair of indices, charging its height to rank card(s). -/
private lemma cheap_index {N : ℕ} (hN : 0 < N) (s : Finset ℕ)
    (hs : s ⊆ Ico N (2 * N)) (hne : s.Nonempty)
    {D : ℝ} (hD : 0 < D) (hsing : ∀ n : ℕ, 0 < n → height n ≤ D * scale n)
    (hpair : ∀ m n : ℕ, m < n → min (height m) (height n) ≤ D * scale (n - m : ℕ)) :
    ∃ i ∈ s, height i ≤ D * scale (2 * N) / scale s.card := by
  have ht := card_pos.mpr hne
  have hsc := scale_pos (Nat.cast_pos.mpr ht)
  by_cases htwo : 2 ≤ s.card
  · obtain ⟨m, hm, n, hn, hmn, hgap⟩ := close_indices N s hs htwo
    have hgap' : ((n - m : ℕ) : ℝ) * (s.card : ℝ) ≤ 2 * N := by
      rwa [Nat.cast_sub hmn.le]
    have hpow := scale_mono (mul_nonneg (Nat.cast_nonneg (n - m)) (Nat.cast_nonneg s.card)) hgap'
    rw [scale_mul (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at hpow
    have hh : min (height m) (height n) ≤ D * scale (2 * N) / scale s.card := by
      apply (le_div_iff₀ hsc).2
      calc
        _ ≤ (D * scale (n - m : ℕ)) * scale s.card :=
          mul_le_mul_of_nonneg_right (hpair m n hmn) hsc.le
        _ ≤ _ := by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hpow hD.le
    rcases min_le_iff.mp hh with hh | hh
    · exact ⟨m, hm, hh⟩
    · exact ⟨n, hn, hh⟩
  · have hone : s.card = 1 := by omega
    obtain ⟨i, hi⟩ := hne
    have hx := mem_Ico.mp (hs hi)
    refine ⟨i, hi, ?_⟩
    rw [hone]
    simp only [Nat.cast_one, scale, Real.one_rpow, div_one]
    exact (hsing i (lt_of_lt_of_le hN hx.1)).trans
      (mul_le_mul_of_nonneg_left (scale_mono (Nat.cast_nonneg _) (by exact_mod_cast hx.2.le)) hD.le)

private def rankWeight (j : ℕ) : ℝ := 1 / scale (j + 1 : ℕ)

private lemma rank_summable : Summable rankWeight := by
  have h := (Real.summable_one_div_nat_rpow (p := 3 / 2)).2 (by norm_num)
  exact (summable_nat_add_iff 1).2 h

private lemma ranks_bound {N : ℕ} (hN : 0 < N) {D : ℝ} (hD : 0 < D)
    (hsing : ∀ n : ℕ, 0 < n → height n ≤ D * scale n)
    (hpair : ∀ m n : ℕ, m < n → min (height m) (height n) ≤ D * scale (n - m : ℕ))
    (s : Finset ℕ) (hs : s ⊆ Ico N (2 * N)) :
    ∑ n ∈ s, height n ≤ (D * scale (2 * N)) * ∑ j ∈ range s.card, rankWeight j := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hempty : s = ∅
    · simp [hempty]
    have hne := Finset.nonempty_iff_ne_empty.mpr hempty
    obtain ⟨i, hi, hcheap⟩ := cheap_index hN s hs hne hD hsing hpair
    have hrest := ih (s.erase i) (erase_ssubset hi) ((erase_subset _ _).trans hs)
    have hcard : (s.erase i).card + 1 = s.card := by
      rw [card_erase_of_mem hi]
      have := card_pos.mpr hne
      omega
    rw [← sum_erase_add _ _ hi, ← hcard, sum_range_succ, mul_add]
    apply add_le_add hrest
    simpa only [rankWeight, hcard, div_eq_mul_inv, one_mul] using hcheap

private def term (n : ℕ) : ℝ := height n / (n : ℝ) ^ 2

private lemma term_nonneg (n : ℕ) : 0 ≤ term n :=
  div_nonneg (abs_nonneg _) (sq_nonneg _)

private lemma block_bound {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) (har : ArithmeticInput c) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 0 < N →
      ∑ n ∈ Ico N (2 * N), term n ≤ B / Real.sqrt N := by
  obtain ⟨D, hD, hsing, hpair⟩ := height_bounds hc hc₁ har
  let H := ∑' j : ℕ, rankWeight j
  have hw (j : ℕ) : 0 < rankWeight j := one_div_pos.mpr (scale_pos (by positivity))
  have hH : 0 ≤ H := tsum_nonneg (fun j => (hw j).le)
  refine ⟨D * scale 2 * (H + 1), mul_pos (mul_pos hD (scale_pos (by norm_num))) (by linarith), ?_⟩
  intro N hN
  have hx : (0 : ℝ) < N := by exact_mod_cast hN
  have hroot := Real.sqrt_pos.2 hx
  have hsum := ranks_bound hN hD hsing hpair (Ico N (2*N)) (fun _ h => h)
  have hpartial := rank_summable.sum_le_tsum (range (Ico N (2*N)).card) (fun j _ => (hw j).le)
  have hu : ∑ n ∈ Ico N (2*N), height n ≤ D * scale (2 * N) * (H + 1) :=
    hsum.trans (mul_le_mul_of_nonneg_left (by change _ ≤ H at hpartial; linarith)
      (mul_nonneg hD.le (scale_pos (by positivity)).le))
  have hscale : scale (N : ℝ) = (N : ℝ) * Real.sqrt N := by
    unfold scale
    rw [Real.sqrt_eq_rpow, show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hx, Real.rpow_one]
  rw [scale_mul (by norm_num) hx.le, hscale] at hu
  calc
    _ ≤ ∑ n ∈ Ico N (2*N), height n / (N : ℝ)^2 := by
      apply sum_le_sum
      intro n hn
      exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hx)
        (by gcongr; exact_mod_cast (mem_Ico.mp hn).1)
    _ = (∑ n ∈ Ico N (2*N), height n) / (N : ℝ)^2 := by rw [Finset.sum_div]
    _ ≤ _ := by
      apply (div_le_div_iff₀ (sq_pos_of_pos hx) hroot).2
      have h := mul_le_mul_of_nonneg_right hu hroot.le
      calc
        _ ≤ _ := h
        _ = _ := by
          linear_combination (D * scale 2 * (N : ℝ) * (H + 1)) * Real.sq_sqrt hx.le

/-- Dyadic blocks starting at any positive N control the whole infinite tail. -/
theorem tail_of_arithmetic {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) (har : ArithmeticInput c) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N →
      Summable (fun j : ℕ => |Real.tan (↑(N + j) : ℝ)| / (↑(N + j) : ℝ)^2) ∧
      (∑' j : ℕ, |Real.tan (↑(N + j) : ℝ)| / (↑(N + j) : ℝ)^2) ≤ C / Real.sqrt N := by
  obtain ⟨B, hB, hblock⟩ := block_bound hc hc₁ har
  let r := 1 / Real.sqrt 2
  have hr₀ : 0 < r := by dsimp [r]; positivity
  have hr₁ : r < 1 := by
    have hs : (1 : ℝ) < Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    exact (div_lt_one (by positivity)).2 hs
  have hgeom := summable_geometric_of_lt_one hr₀.le hr₁
  let G : ℝ := ∑' j : ℕ, r^j
  have hG : 0 ≤ G := tsum_nonneg (fun _ => pow_nonneg hr₀.le _)
  refine ⟨B * (G + 1), mul_pos hB (by linarith), ?_⟩
  intro N hN
  have hx : (0 : ℝ) < N := by exact_mod_cast hN
  have hsqrt (j : ℕ) : Real.sqrt ((2^j * N : ℕ) : ℝ) =
      (Real.sqrt 2)^j * Real.sqrt N := by
    push_cast
    rw [Real.sqrt_mul (by positivity)]
    congr 1
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  have hb (j : ℕ) : ∑ i ∈ Ico (2^j * N) (2^(j+1) * N), term i ≤
      (B / Real.sqrt N) * r^j := by
    rw [show (2^(j+1) * N : ℕ) = 2*(2^j*N) by ring]
    apply (hblock _ (by positivity)).trans_eq
    rw [hsqrt]
    dsimp [r]
    rw [div_pow, one_pow]
    ring
  have hfinite (k : ℕ) : ∑ i ∈ Ico N (2^k * N), term i ≤
      (B / Real.sqrt N) * ∑ j ∈ range k, r^j := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hleft : N ≤ 2^k * N := Nat.le_mul_of_pos_left _ (by positivity)
      have hright : 2^k*N ≤ 2^(k+1)*N := by
        rw [pow_succ]
        nlinarith [Nat.zero_le (2^k*N)]
      rw [← Finset.sum_Ico_consecutive term hleft hright, sum_range_succ, mul_add]
      exact add_le_add ih (hb k)
  have hall (M : ℕ) : (∑ j ∈ range M, term (N+j)) ≤ B * (G + 1) / Real.sqrt N := by
    let k := (N + M) + 1
    have hbig : N + M ≤ 2^k * N := by
      have hp : N + M ≤ 2^k := by
        have hs : ∀ t : ℕ, t + 1 ≤ 2^t := by
          intro t
          induction t with
          | zero => simp
          | succ t ih => rw [pow_succ]; omega
        exact (by omega : N + M ≤ k + 1).trans (hs k)
      exact hp.trans (Nat.le_mul_of_pos_right _ hN)
    calc
      _ = ∑ j ∈ Ico N (N + M), term j := by rw [Finset.sum_Ico_eq_sum_range]; simp
      _ ≤ ∑ j ∈ Ico N (2^k*N), term j := Finset.sum_le_sum_of_subset_of_nonneg
        (fun x hx => mem_Ico.mpr ⟨(mem_Ico.mp hx).1, lt_of_lt_of_le (mem_Ico.mp hx).2 hbig⟩)
        (fun x _ _ => term_nonneg x)
      _ ≤ _ := hfinite k
      _ ≤ (B / Real.sqrt N) * (G + 1) := by
        have hp := hgeom.sum_le_tsum (range k) (fun j _ => pow_nonneg hr₀.le j)
        exact mul_le_mul_of_nonneg_left (by change _ ≤ G at hp; linarith) (by positivity)
      _ = _ := by ring
  exact ⟨summable_of_sum_range_le (fun j => term_nonneg (N+j)) hall,
    Real.tsum_le_of_sum_range_le (fun j => term_nonneg (N+j)) hall⟩

end
end TangentSeries
