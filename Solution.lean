module

public import Mathlib.Geometry.Euclidean.Similarity
public import Mathlib.Topology.MetricSpace.Congruence

@[expose] public section

open Affine
open scoped Congruent EuclideanGeometry

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Erdos633

section SqHelpers

/-- Affine homothety `x ↦ v + c • x` on `ℝ²`. -/
noncomputable def sqHomothety (v : ℝ²) (c : ℝ) : ℝ² →ᵃ[ℝ] ℝ² where
  toFun x := v + c • x
  linear := c • LinearMap.id
  map_vadd' p u := by
    simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_apply, smul_add]
    abel

lemma sqHomothety_injective (v : ℝ²) {c : ℝ} (hc : c ≠ 0) :
    Function.Injective (sqHomothety v c) := by
  intro x y h
  change v + c • x = v + c • y at h
  exact smul_right_injective ℝ² hc (add_left_cancel h)

/-- Two homotheties of the same triangle with equal `|c|` produce congruent triangles. -/
lemma congruent_map_sqHomothety (T : Triangle ℝ ℝ²) (v₁ v₂ : ℝ²) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (habs : |c₁| = |c₂|) :
    (T.map (sqHomothety v₁ c₁) (sqHomothety_injective v₁ hc₁)).points ≅
      (T.map (sqHomothety v₂ c₂) (sqHomothety_injective v₂ hc₂)).points := by
  intro i₁ i₂
  rw [edist_dist, edist_dist]
  congr 1
  change dist (v₁ + c₁ • T.points i₁) (v₁ + c₁ • T.points i₂) =
    dist (v₂ + c₂ • T.points i₁) (v₂ + c₂ • T.points i₂)
  rw [dist_eq_norm, dist_eq_norm]
  have h1 : (v₁ + c₁ • T.points i₁) - (v₁ + c₁ • T.points i₂) =
      c₁ • (T.points i₁ - T.points i₂) := by
    rw [smul_sub]; abel
  have h2 : (v₂ + c₂ • T.points i₁) - (v₂ + c₂ • T.points i₂) =
      c₂ • (T.points i₁ - T.points i₂) := by
    rw [smul_sub]; abel
  rw [h1, h2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, habs]

lemma sq_affineCombination_eq_sum (T : Triangle ℝ ℝ²) (w : Fin 3 → ℝ) (hw : ∑ i, w i = 1) :
    Finset.univ.affineCombination ℝ T.points w = ∑ i : Fin 3, w i • T.points i :=
  Finset.univ.affineCombination_eq_linear_combination T.points w hw

lemma sq_barycentric_unique (T : Triangle ℝ ℝ²) {u v : Fin 3 → ℝ}
    (hu : ∑ i, u i = 1) (hv : ∑ i, v i = 1)
    (heq : ∑ i : Fin 3, u i • T.points i = ∑ i : Fin 3, v i • T.points i) :
    u = v := by
  have hcomb : Finset.univ.affineCombination ℝ T.points u =
      Finset.univ.affineCombination ℝ T.points v := by
    rw [sq_affineCombination_eq_sum T u hu, sq_affineCombination_eq_sum T v hv, heq]
  exact (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ T.points).1
    T.independent u v hu hv hcomb

lemma sq_mem_closedInterior_iff (T : Triangle ℝ ℝ²) (p : ℝ²) :
    p ∈ T.closedInterior ↔
      ∃ w : Fin 3 → ℝ, (∑ i, w i = 1) ∧ (∀ i, 0 ≤ w i) ∧ p = ∑ i : Fin 3, w i • T.points i := by
  constructor
  · rintro ⟨w, hw1, hw0, rfl⟩
    exact ⟨w, hw1, fun i => (hw0 i).1, sq_affineCombination_eq_sum T w hw1⟩
  · rintro ⟨w, hw1, hw0, rfl⟩
    refine ⟨w, hw1, fun i => ⟨hw0 i, ?_⟩, sq_affineCombination_eq_sum T w hw1⟩
    have hle : w i ≤ ∑ j : Fin 3, w j :=
      Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)
    linarith

lemma sq_mem_interior_iff (T : Triangle ℝ ℝ²) (p : ℝ²) :
    p ∈ T.interior ↔
      ∃ w : Fin 3 → ℝ, (∑ i, w i = 1) ∧ (∀ i, 0 < w i) ∧ p = ∑ i : Fin 3, w i • T.points i := by
  constructor
  · rintro ⟨w, hw1, hw0, rfl⟩
    exact ⟨w, hw1, fun i => (hw0 i).1, sq_affineCombination_eq_sum T w hw1⟩
  · rintro ⟨w, hw1, hw0, rfl⟩
    refine ⟨w, hw1, fun i => ⟨hw0 i, ?_⟩, sq_affineCombination_eq_sum T w hw1⟩
    have hsum : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three] using hw1
    have h0 := hw0 0; have h1 := hw0 1; have h2 := hw0 2
    match i with
    | 0 => linarith
    | 1 => linarith
    | 2 => linarith

/-- Barycentric homothety triangle `x ↦ (∑ b_i P_i) + c • x`. -/
noncomputable def sqBaryTri (T : Triangle ℝ ℝ²) (b : Fin 3 → ℝ) (c : ℝ) (hc : c ≠ 0) :
    Triangle ℝ ℝ² :=
  T.map (sqHomothety (∑ i : Fin 3, b i • T.points i) c)
    (sqHomothety_injective _ hc)

lemma sqBaryTri_points_comb (T : Triangle ℝ ℝ²) (b : Fin 3 → ℝ) {c : ℝ} (hc : c ≠ 0)
    (w : Fin 3 → ℝ) (hw : ∑ i, w i = 1) :
    ∑ i : Fin 3, w i • (sqBaryTri T b c hc).points i =
      ∑ i : Fin 3, (b i + c * w i) • T.points i := by
  have hpt : ∀ i, (sqBaryTri T b c hc).points i =
      (∑ j : Fin 3, b j • T.points j) + c • T.points i := fun _ => rfl
  simp_rw [hpt, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw, one_smul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_smul, smul_smul, mul_comm (w i) c]

lemma mem_sqBaryTri_closedInterior_iff (T : Triangle ℝ ℝ²) (b : Fin 3 → ℝ) {c : ℝ} (hc : c ≠ 0)
    (p : ℝ²) :
    p ∈ (sqBaryTri T b c hc).closedInterior ↔
      ∃ w : Fin 3 → ℝ, (∑ i, w i = 1) ∧ (∀ i, 0 ≤ w i) ∧
        p = ∑ i : Fin 3, (b i + c * w i) • T.points i := by
  rw [sq_mem_closedInterior_iff]
  constructor
  · rintro ⟨w, hw1, hw0, rfl⟩
    exact ⟨w, hw1, hw0, sqBaryTri_points_comb T b hc w hw1⟩
  · rintro ⟨w, hw1, hw0, rfl⟩
    exact ⟨w, hw1, hw0, (sqBaryTri_points_comb T b hc w hw1).symm⟩

lemma mem_sqBaryTri_interior_iff (T : Triangle ℝ ℝ²) (b : Fin 3 → ℝ) {c : ℝ} (hc : c ≠ 0)
    (p : ℝ²) :
    p ∈ (sqBaryTri T b c hc).interior ↔
      ∃ w : Fin 3 → ℝ, (∑ i, w i = 1) ∧ (∀ i, 0 < w i) ∧
        p = ∑ i : Fin 3, (b i + c * w i) • T.points i := by
  rw [sq_mem_interior_iff]
  constructor
  · rintro ⟨w, hw1, hw0, rfl⟩
    exact ⟨w, hw1, hw0, sqBaryTri_points_comb T b hc w hw1⟩
  · rintro ⟨w, hw1, hw0, rfl⟩
    exact ⟨w, hw1, hw0, (sqBaryTri_points_comb T b hc w hw1).symm⟩

lemma sqBaryTri_weights_sum (b w : Fin 3 → ℝ) (c : ℝ)
    (hbc : (∑ i : Fin 3, b i) + c = 1) (hw : ∑ i : Fin 3, w i = 1) :
    ∑ i : Fin 3, (b i + c * w i) = 1 := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw, mul_one, hbc]

lemma sqBaryTri_closedInterior_subset_pos (T : Triangle ℝ ℝ²) (b : Fin 3 → ℝ) {c : ℝ}
    (hc : 0 < c) (hbc : (∑ i : Fin 3, b i) + c = 1) (hb0 : ∀ i, 0 ≤ b i) :
    (sqBaryTri T b c hc.ne').closedInterior ⊆ T.closedInterior := by
  intro p hp
  rw [mem_sqBaryTri_closedInterior_iff] at hp
  rcases hp with ⟨w, hw1, hw0, rfl⟩
  rw [sq_mem_closedInterior_iff]
  refine ⟨fun i => b i + c * w i, sqBaryTri_weights_sum b w c hbc hw1, ?_, rfl⟩
  intro i
  nlinarith [hb0 i, hw0 i]

lemma sqBaryTri_closedInterior_subset_neg (T : Triangle ℝ ℝ²) (b : Fin 3 → ℝ) {c : ℝ}
    (hc : c < 0) (hbc : (∑ i : Fin 3, b i) + c = 1) (hb0 : ∀ i, 0 ≤ b i + c) :
    (sqBaryTri T b c hc.ne).closedInterior ⊆ T.closedInterior := by
  intro p hp
  rw [mem_sqBaryTri_closedInterior_iff] at hp
  rcases hp with ⟨w, hw1, hw0, rfl⟩
  rw [sq_mem_closedInterior_iff]
  refine ⟨fun i => b i + c * w i, sqBaryTri_weights_sum b w c hbc hw1, ?_, rfl⟩
  intro i
  have hle : w i ≤ 1 := by
    have h := Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)
    linarith
  nlinarith [hb0 i, hle, hc]

def sqVec3 (a₀ a₁ a₂ : ℝ) : Fin 3 → ℝ
  | 0 => a₀
  | 1 => a₁
  | 2 => a₂

@[simp] lemma sqVec3_0 (a₀ a₁ a₂ : ℝ) : sqVec3 a₀ a₁ a₂ 0 = a₀ := rfl
@[simp] lemma sqVec3_1 (a₀ a₁ a₂ : ℝ) : sqVec3 a₀ a₁ a₂ 1 = a₁ := rfl
@[simp] lemma sqVec3_2 (a₀ a₁ a₂ : ℝ) : sqVec3 a₀ a₁ a₂ 2 = a₂ := rfl

lemma sum_sqVec3 (a₀ a₁ a₂ : ℝ) : ∑ i : Fin 3, sqVec3 a₀ a₁ a₂ i = a₀ + a₁ + a₂ := by
  simp [Fin.sum_univ_three]

lemma sq_nat_eq_of_open_unit_overlap {a b : ℕ} {x : ℝ}
    (ha1 : (a : ℝ) < x) (ha2 : x < (a : ℝ) + 1)
    (hb1 : (b : ℝ) < x) (hb2 : x < (b : ℝ) + 1) : a = b := by
  have h1 : (a : ℝ) < (b : ℝ) + 1 := lt_trans ha1 hb2
  have h2 : (b : ℝ) < (a : ℝ) + 1 := lt_trans hb1 ha2
  have h1' : a < b + 1 := by exact_mod_cast h1
  have h2' : b < a + 1 := by exact_mod_cast h2
  omega

lemma n_pos_real {n : ℕ} (hn : n ≠ 0) : (0 : ℝ) < (n : ℝ) := by
  exact_mod_cast Nat.pos_of_ne_zero hn

lemma inv_n_pos {n : ℕ} (hn : n ≠ 0) : (0 : ℝ) < 1 / (n : ℝ) :=
  div_pos one_pos (n_pos_real hn)

lemma neg_inv_n_neg {n : ℕ} (hn : n ≠ 0) : -(1 / (n : ℝ)) < 0 :=
  neg_lt_zero.mpr (inv_n_pos hn)

/-- Grid piece indexed by `(a, b) : Fin n × Fin n`:
- if `a + b < n`, upward triangle at `(a, b)` with scale `+1/n`;
- if `n ≤ a + b`, downward triangle at `(n - 1 - a, n - 1 - b)` with scale `-1/n`. -/
noncomputable def sqGridPiece (T : Triangle ℝ ℝ²) (n : ℕ) (hn : n ≠ 0) (ab : Fin n × Fin n) :
    Triangle ℝ ℝ² :=
  if ab.1.val + ab.2.val < n then
    sqBaryTri T
      (sqVec3 (((n : ℝ) - 1 - (ab.1.val : ℝ) - (ab.2.val : ℝ)) / (n : ℝ))
              ((ab.1.val : ℝ) / (n : ℝ))
              ((ab.2.val : ℝ) / (n : ℝ)))
      (1 / (n : ℝ)) (inv_n_pos hn).ne'
  else
    let i : ℕ := n - 1 - ab.1.val
    let j : ℕ := n - 1 - ab.2.val
    sqBaryTri T
      (sqVec3 (((n : ℝ) - 1 - (i : ℝ) - (j : ℝ)) / (n : ℝ))
              (((i : ℝ) + 1) / (n : ℝ))
              (((j : ℝ) + 1) / (n : ℝ)))
      (-(1 / (n : ℝ))) (neg_inv_n_neg hn).ne

lemma sqGridPiece_congruent (T : Triangle ℝ ℝ²) (n : ℕ) (hn : n ≠ 0)
    (p₁ p₂ : Fin n × Fin n) :
    (sqGridPiece T n hn p₁).points ≅ (sqGridPiece T n hn p₂).points := by
  unfold sqGridPiece sqBaryTri
  split_ifs
  · exact congruent_map_sqHomothety T _ _ (inv_n_pos hn).ne' (inv_n_pos hn).ne' (by simp)
  · exact congruent_map_sqHomothety T _ _ (inv_n_pos hn).ne' (neg_inv_n_neg hn).ne (by simp)
  · exact congruent_map_sqHomothety T _ _ (neg_inv_n_neg hn).ne (inv_n_pos hn).ne' (by simp)
  · exact congruent_map_sqHomothety T _ _ (neg_inv_n_neg hn).ne (neg_inv_n_neg hn).ne (by simp)

lemma sqGridPiece_closedInterior_subset (T : Triangle ℝ ℝ²) (n : ℕ) (hn : n ≠ 0)
    (ab : Fin n × Fin n) :
    (sqGridPiece T n hn ab).closedInterior ⊆ T.closedInterior := by
  have hnR : (0 : ℝ) < (n : ℝ) := n_pos_real hn
  have hn0 : (n : ℝ) ≠ 0 := hnR.ne'
  unfold sqGridPiece
  split_ifs with h
  · apply sqBaryTri_closedInterior_subset_pos T _ (inv_n_pos hn)
    · rw [sum_sqVec3]; field_simp [hn0]; ring
    · intro k
      match k with
      | 0 =>
        simp only [sqVec3_0]
        apply div_nonneg _ hnR.le
        have hle : (ab.1.val : ℝ) + (ab.2.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h
        linarith
      | 1 => simp only [sqVec3_1]; exact div_nonneg (Nat.cast_nonneg _) hnR.le
      | 2 => simp only [sqVec3_2]; exact div_nonneg (Nat.cast_nonneg _) hnR.le
  · dsimp only
    apply sqBaryTri_closedInterior_subset_neg T _ (neg_inv_n_neg hn)
    · rw [sum_sqVec3]; field_simp [hn0]; ring
    · intro k
      have ha : ab.1.val < n := ab.1.isLt
      have hb : ab.2.val < n := ab.2.isLt
      have hge : n ≤ ab.1.val + ab.2.val := Nat.le_of_not_lt h
      have hij : (n - 1 - ab.1.val) + (n - 1 - ab.2.val) + 2 ≤ n := by omega
      match k with
      | 0 =>
        simp only [sqVec3_0]
        have hcast : ((n - 1 - ab.1.val : ℕ) : ℝ) + ((n - 1 - ab.2.val : ℕ) : ℝ) + 2 ≤ (n : ℝ) := by
          exact_mod_cast hij
        have hsub : ((n : ℝ) - 1 - ((n - 1 - ab.1.val : ℕ) : ℝ) - ((n - 1 - ab.2.val : ℕ) : ℝ)) / (n : ℝ) +
            -(1 / (n : ℝ)) =
            ((n : ℝ) - 2 - ((n - 1 - ab.1.val : ℕ) : ℝ) - ((n - 1 - ab.2.val : ℕ) : ℝ)) / (n : ℝ) := by
          field_simp [hn0]; ring
        rw [hsub]
        exact div_nonneg (by linarith) hnR.le
      | 1 =>
        simp only [sqVec3_1]
        have hsub : (((n - 1 - ab.1.val : ℕ) : ℝ) + 1) / (n : ℝ) + -(1 / (n : ℝ)) =
            ((n - 1 - ab.1.val : ℕ) : ℝ) / (n : ℝ) := by field_simp [hn0]; ring
        rw [hsub]
        exact div_nonneg (Nat.cast_nonneg _) hnR.le
      | 2 =>
        simp only [sqVec3_2]
        have hsub : (((n - 1 - ab.2.val : ℕ) : ℝ) + 1) / (n : ℝ) + -(1 / (n : ℝ)) =
            ((n - 1 - ab.2.val : ℕ) : ℝ) / (n : ℝ) := by field_simp [hn0]; ring
        rw [hsub]
        exact div_nonneg (Nat.cast_nonneg _) hnR.le

/-- Extract barycentric bounds of a point in the interior of `sqGridPiece`. -/
lemma sqGridPiece_interior_bary (T : Triangle ℝ ℝ²) (n : ℕ) (hn : n ≠ 0)
    (ab : Fin n × Fin n) {p : ℝ²} (hp : p ∈ (sqGridPiece T n hn ab).interior) :
    ∃ w : Fin 3 → ℝ, (∑ k, w k = 1) ∧ p = ∑ k : Fin 3, w k • T.points k ∧
      (if ab.1.val + ab.2.val < n then
        (ab.1.val : ℝ) < (n : ℝ) * w 1 ∧ (n : ℝ) * w 1 < (ab.1.val : ℝ) + 1 ∧
        (ab.2.val : ℝ) < (n : ℝ) * w 2 ∧ (n : ℝ) * w 2 < (ab.2.val : ℝ) + 1 ∧
        (n : ℝ) * (w 1 + w 2) < (ab.1.val : ℝ) + (ab.2.val : ℝ) + 1
      else
        ((n - 1 - ab.1.val : ℕ) : ℝ) < (n : ℝ) * w 1 ∧
        (n : ℝ) * w 1 < ((n - 1 - ab.1.val : ℕ) : ℝ) + 1 ∧
        ((n - 1 - ab.2.val : ℕ) : ℝ) < (n : ℝ) * w 2 ∧
        (n : ℝ) * w 2 < ((n - 1 - ab.2.val : ℕ) : ℝ) + 1 ∧
        ((n - 1 - ab.1.val : ℕ) : ℝ) + ((n - 1 - ab.2.val : ℕ) : ℝ) + 1 < (n : ℝ) * (w 1 + w 2)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := n_pos_real hn
  have hn0 : (n : ℝ) ≠ 0 := hnR.ne'
  unfold sqGridPiece at hp
  split_ifs at hp with h
  · rw [mem_sqBaryTri_interior_iff] at hp
    rcases hp with ⟨u, hu1, hu0, rfl⟩
    have hsumu : u 0 + u 1 + u 2 = 1 := by simpa [Fin.sum_univ_three] using hu1
    have hu0_pos := hu0 0; have hu1_pos := hu0 1; have hu2_pos := hu0 2
    let w : Fin 3 → ℝ := fun k =>
      sqVec3 (((n : ℝ) - 1 - (ab.1.val : ℝ) - (ab.2.val : ℝ)) / (n : ℝ))
             ((ab.1.val : ℝ) / (n : ℝ))
             ((ab.2.val : ℝ) / (n : ℝ)) k + (1 / (n : ℝ)) * u k
    refine ⟨w, ?_, rfl, ?_⟩
    · apply sqBaryTri_weights_sum _ _ _ _ hu1
      rw [sum_sqVec3]; field_simp [hn0]; ring
    · simp only [h, ↓reduceIte]
      have hw1 : (n : ℝ) * w 1 = (ab.1.val : ℝ) + u 1 := by
        dsimp only [w]; simp only [sqVec3_1]; field_simp [hn0]
      have hw2 : (n : ℝ) * w 2 = (ab.2.val : ℝ) + u 2 := by
        dsimp only [w]; simp only [sqVec3_2]; field_simp [hn0]
      have hw12 : (n : ℝ) * (w 1 + w 2) = (ab.1.val : ℝ) + (ab.2.val : ℝ) + (u 1 + u 2) := by
        linarith
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · dsimp only at hp
    rw [mem_sqBaryTri_interior_iff] at hp
    rcases hp with ⟨u, hu1, hu0, rfl⟩
    have hsumu : u 0 + u 1 + u 2 = 1 := by simpa [Fin.sum_univ_three] using hu1
    have hu0_pos := hu0 0; have hu1_pos := hu0 1; have hu2_pos := hu0 2
    let i : ℕ := n - 1 - ab.1.val
    let j : ℕ := n - 1 - ab.2.val
    let w : Fin 3 → ℝ := fun k =>
      sqVec3 (((n : ℝ) - 1 - (i : ℝ) - (j : ℝ)) / (n : ℝ))
             (((i : ℝ) + 1) / (n : ℝ))
             (((j : ℝ) + 1) / (n : ℝ)) k + (-(1 / (n : ℝ))) * u k
    refine ⟨w, ?_, rfl, ?_⟩
    · apply sqBaryTri_weights_sum _ _ _ _ hu1
      rw [sum_sqVec3]; field_simp [hn0]; ring
    · simp only [h, ↓reduceIte]
      have hw1 : (n : ℝ) * w 1 = (i : ℝ) + 1 - u 1 := by
        dsimp only [w]; simp only [sqVec3_1]; field_simp [hn0]; ring
      have hw2 : (n : ℝ) * w 2 = (j : ℝ) + 1 - u 2 := by
        dsimp only [w]; simp only [sqVec3_2]; field_simp [hn0]; ring
      have hw12 : (n : ℝ) * (w 1 + w 2) = (i : ℝ) + (j : ℝ) + 2 - (u 1 + u 2) := by
        linarith
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

lemma sqGridPiece_pairwise_disjoint (T : Triangle ℝ ℝ²) (n : ℕ) (hn : n ≠ 0) :
    Pairwise (fun p₁ p₂ : Fin n × Fin n =>
      Disjoint (sqGridPiece T n hn p₁).interior (sqGridPiece T n hn p₂).interior) := by
  intro p₁ p₂ hne
  rw [Set.disjoint_left]
  intro q hq1 hq2
  rcases sqGridPiece_interior_bary T n hn p₁ hq1 with ⟨w₁, hw₁, rfl, hb₁⟩
  rcases sqGridPiece_interior_bary T n hn p₂ hq2 with ⟨w₂, hw₂, hpeq, hb₂⟩
  have hw : w₁ = w₂ := sq_barycentric_unique T hw₁ hw₂ hpeq
  subst hw
  by_cases h1 : p₁.1.val + p₁.2.val < n <;> by_cases h2 : p₂.1.val + p₂.2.val < n
  · simp only [h1, ↓reduceIte] at hb₁; simp only [h2, ↓reduceIte] at hb₂
    have ha : p₁.1.val = p₂.1.val :=
      sq_nat_eq_of_open_unit_overlap hb₁.1 hb₁.2.1 hb₂.1 hb₂.2.1
    have hb : p₁.2.val = p₂.2.val :=
      sq_nat_eq_of_open_unit_overlap hb₁.2.2.1 hb₁.2.2.2.1 hb₂.2.2.1 hb₂.2.2.2.1
    exact hne (Prod.ext (Fin.ext ha) (Fin.ext hb))
  · simp only [h1, ↓reduceIte] at hb₁; simp only [h2, ↓reduceIte] at hb₂
    have ha : p₁.1.val = n - 1 - p₂.1.val :=
      sq_nat_eq_of_open_unit_overlap hb₁.1 hb₁.2.1 hb₂.1 hb₂.2.1
    have hb : p₁.2.val = n - 1 - p₂.2.val :=
      sq_nat_eq_of_open_unit_overlap hb₁.2.2.1 hb₁.2.2.2.1 hb₂.2.2.1 hb₂.2.2.2.1
    have hlt := hb₁.2.2.2.2
    have hgt := hb₂.2.2.2.2
    rw [← ha, ← hb] at hgt
    linarith
  · simp only [h1, ↓reduceIte] at hb₁; simp only [h2, ↓reduceIte] at hb₂
    have ha : n - 1 - p₁.1.val = p₂.1.val :=
      sq_nat_eq_of_open_unit_overlap hb₁.1 hb₁.2.1 hb₂.1 hb₂.2.1
    have hb : n - 1 - p₁.2.val = p₂.2.val :=
      sq_nat_eq_of_open_unit_overlap hb₁.2.2.1 hb₁.2.2.2.1 hb₂.2.2.1 hb₂.2.2.2.1
    have hgt := hb₁.2.2.2.2
    have hlt := hb₂.2.2.2.2
    rw [ha, hb] at hgt
    linarith
  · simp only [h1, ↓reduceIte] at hb₁; simp only [h2, ↓reduceIte] at hb₂
    have ha : n - 1 - p₁.1.val = n - 1 - p₂.1.val :=
      sq_nat_eq_of_open_unit_overlap hb₁.1 hb₁.2.1 hb₂.1 hb₂.2.1
    have hb : n - 1 - p₁.2.val = n - 1 - p₂.2.val :=
      sq_nat_eq_of_open_unit_overlap hb₁.2.2.1 hb₁.2.2.2.1 hb₂.2.2.1 hb₂.2.2.2.1
    have h1a := p₁.1.isLt; have h2a := p₂.1.isLt
    have h1b := p₁.2.isLt; have h2b := p₂.2.isLt
    have ha' : p₁.1.val = p₂.1.val := by omega
    have hb' : p₁.2.val = p₂.2.val := by omega
    exact hne (Prod.ext (Fin.ext ha') (Fin.ext hb'))

/-- Membership helper for an upward piece `(a, b)` with `a + b < n`. -/
lemma mem_upGridPiece_of_bary (T : Triangle ℝ ℝ²) (n : ℕ) (hn : n ≠ 0)
    (a b : ℕ) (ha : a < n) (hb : b < n) (hab : a + b < n)
    {w : Fin 3 → ℝ} (hw1 : ∑ k, w k = 1)
    (h1 : (a : ℝ) ≤ (n : ℝ) * w 1) (h2 : (b : ℝ) ≤ (n : ℝ) * w 2)
    (h12 : (n : ℝ) * (w 1 + w 2) ≤ (a : ℝ) + (b : ℝ) + 1) :
    (∑ k : Fin 3, w k • T.points k) ∈
      (sqGridPiece T n hn (⟨a, ha⟩, ⟨b, hb⟩)).closedInterior := by
  have hnR : (0 : ℝ) < (n : ℝ) := n_pos_real hn
  have hn0 : (n : ℝ) ≠ 0 := hnR.ne'
  have hsumw : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three] using hw1
  unfold sqGridPiece
  simp only [hab, ↓reduceIte, mem_sqBaryTri_closedInterior_iff]
  let u : Fin 3 → ℝ := sqVec3
    ((n : ℝ) * w 0 - ((n : ℝ) - 1 - (a : ℝ) - (b : ℝ)))
    ((n : ℝ) * w 1 - (a : ℝ))
    ((n : ℝ) * w 2 - (b : ℝ))
  refine ⟨u, ?_, ?_, ?_⟩
  · dsimp only [u]; rw [sum_sqVec3]; nlinarith [hsumw]
  · intro k
    match k with
    | 0 => dsimp only [u]; simp only [sqVec3_0]; nlinarith [hsumw]
    | 1 => dsimp only [u]; simp only [sqVec3_1]; linarith
    | 2 => dsimp only [u]; simp only [sqVec3_2]; linarith
  · refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    match k with
    | 0 => dsimp only [u]; simp only [sqVec3_0]; field_simp [hn0]; ring
    | 1 => dsimp only [u]; simp only [sqVec3_1]; field_simp [hn0]; ring
    | 2 => dsimp only [u]; simp only [sqVec3_2]; field_simp [hn0]; ring

/-- Membership helper for a downward piece `(i, j)` with `i + j + 2 ≤ n`. -/
lemma mem_downGridPiece_of_bary (T : Triangle ℝ ℝ²) (n : ℕ) (hn : n ≠ 0)
    (i j : ℕ) (hij : i + j + 2 ≤ n)
    {w : Fin 3 → ℝ} (hw1 : ∑ k, w k = 1)
    (h1 : (n : ℝ) * w 1 ≤ (i : ℝ) + 1) (h2 : (n : ℝ) * w 2 ≤ (j : ℝ) + 1)
    (h12 : (i : ℝ) + (j : ℝ) + 1 ≤ (n : ℝ) * (w 1 + w 2)) :
    (∑ k : Fin 3, w k • T.points k) ∈
      (sqGridPiece T n hn (⟨n - 1 - i, by omega⟩, ⟨n - 1 - j, by omega⟩)).closedInterior := by
  have hnR : (0 : ℝ) < (n : ℝ) := n_pos_real hn
  have hn0 : (n : ℝ) ≠ 0 := hnR.ne'
  have hsumw : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three] using hw1
  have hnot : ¬ ((n - 1 - i) + (n - 1 - j) < n) := by omega
  have hi_eq : n - 1 - (n - 1 - i) = i := by omega
  have hj_eq : n - 1 - (n - 1 - j) = j := by omega
  unfold sqGridPiece
  simp only [hnot, ↓reduceIte]
  rw [hi_eq, hj_eq, mem_sqBaryTri_closedInterior_iff]
  let u : Fin 3 → ℝ := sqVec3
    (((n : ℝ) - 1 - (i : ℝ) - (j : ℝ)) - (n : ℝ) * w 0)
    (((i : ℝ) + 1) - (n : ℝ) * w 1)
    (((j : ℝ) + 1) - (n : ℝ) * w 2)
  refine ⟨u, ?_, ?_, ?_⟩
  · dsimp only [u]; rw [sum_sqVec3]; nlinarith [hsumw]
  · intro k
    match k with
    | 0 => dsimp only [u]; simp only [sqVec3_0]; nlinarith [hsumw]
    | 1 => dsimp only [u]; simp only [sqVec3_1]; linarith
    | 2 => dsimp only [u]; simp only [sqVec3_2]; linarith
  · refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    match k with
    | 0 => dsimp only [u]; simp only [sqVec3_0]; field_simp [hn0]; ring
    | 1 => dsimp only [u]; simp only [sqVec3_1]; field_simp [hn0]; ring
    | 2 => dsimp only [u]; simp only [sqVec3_2]; field_simp [hn0]; ring

lemma sqGridPiece_union_closedInterior (T : Triangle ℝ ℝ²) (n : ℕ) (hn : n ≠ 0) :
    ⋃ ab : Fin n × Fin n, (sqGridPiece T n hn ab).closedInterior = T.closedInterior := by
  have hnR : (0 : ℝ) < (n : ℝ) := n_pos_real hn
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset (sqGridPiece_closedInterior_subset T n hn)
  · intro p hp
    rw [sq_mem_closedInterior_iff] at hp
    rcases hp with ⟨w, hw1, hw0, rfl⟩
    have hsumw : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three] using hw1
    have hw0_0 := hw0 0; have hw0_1 := hw0 1; have hw0_2 := hw0 2
    have hx0 : 0 ≤ (n : ℝ) * w 1 := mul_nonneg hnR.le hw0_1
    have hy0 : 0 ≤ (n : ℝ) * w 2 := mul_nonneg hnR.le hw0_2
    have hxy_le : (n : ℝ) * (w 1 + w 2) ≤ (n : ℝ) := by nlinarith
    rw [Set.mem_iUnion]
    by_cases hw1_eq : w 1 = 1
    · have hw2_eq : w 2 = 0 := by linarith
      refine ⟨(⟨n - 1, by omega⟩, ⟨0, by omega⟩), ?_⟩
      apply mem_upGridPiece_of_bary T n hn (n - 1) 0 (by omega) (by omega) (by omega) hw1
      · have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn), Nat.cast_one]
        rw [this, hw1_eq]; linarith
      · simp [hw2_eq]
      · have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn), Nat.cast_one]
        rw [this, hw1_eq, hw2_eq]; simp
    · by_cases hw2_eq : w 2 = 1
      · have hw1_eq0 : w 1 = 0 := by linarith
        refine ⟨(⟨0, by omega⟩, ⟨n - 1, by omega⟩), ?_⟩
        apply mem_upGridPiece_of_bary T n hn 0 (n - 1) (by omega) (by omega) (by omega) hw1
        · simp [hw1_eq0]
        · have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn), Nat.cast_one]
          rw [this, hw2_eq]; linarith
        · have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn), Nat.cast_one]
          rw [this, hw1_eq0, hw2_eq]; simp
      · have hw1_lt : w 1 < 1 := lt_of_le_of_ne (by linarith) hw1_eq
        have hw2_lt : w 2 < 1 := lt_of_le_of_ne (by linarith) hw2_eq
        have hx_lt : (n : ℝ) * w 1 < (n : ℝ) := by nlinarith
        have hy_lt : (n : ℝ) * w 2 < (n : ℝ) := by nlinarith
        set i : ℕ := ⌊(n : ℝ) * w 1⌋₊
        set j : ℕ := ⌊(n : ℝ) * w 2⌋₊
        have hi_le : (i : ℝ) ≤ (n : ℝ) * w 1 := Nat.floor_le hx0
        have hi_gt : (n : ℝ) * w 1 < (i : ℝ) + 1 := Nat.lt_floor_add_one _
        have hj_le : (j : ℝ) ≤ (n : ℝ) * w 2 := Nat.floor_le hy0
        have hj_gt : (n : ℝ) * w 2 < (j : ℝ) + 1 := Nat.lt_floor_add_one _
        have hi_lt : i < n := (Nat.floor_lt hx0).mpr hx_lt
        have hj_lt : j < n := (Nat.floor_lt hy0).mpr hy_lt
        have hij_le_real : (i : ℝ) + (j : ℝ) ≤ (n : ℝ) := by linarith
        have hij_le : i + j ≤ n := by exact_mod_cast hij_le_real
        by_cases hij_eq : i + j = n
        · have hi_pos : 1 ≤ i := by omega
          refine ⟨(⟨i - 1, by omega⟩, ⟨j, hj_lt⟩), ?_⟩
          apply mem_upGridPiece_of_bary T n hn (i - 1) j (by omega) hj_lt (by omega) hw1
          · have : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by rw [Nat.cast_sub hi_pos, Nat.cast_one]
            linarith
          · exact hj_le
          · have : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by rw [Nat.cast_sub hi_pos, Nat.cast_one]
            have hcast : (i : ℝ) + (j : ℝ) = (n : ℝ) := by exact_mod_cast hij_eq
            linarith
        · have hij_lt : i + j < n := by omega
          by_cases hdiag : (n : ℝ) * (w 1 + w 2) ≤ (i : ℝ) + (j : ℝ) + 1
          · refine ⟨(⟨i, hi_lt⟩, ⟨j, hj_lt⟩), ?_⟩
            exact mem_upGridPiece_of_bary T n hn i j hi_lt hj_lt hij_lt hw1 hi_le hj_le hdiag
          · push Not at hdiag
            have hij2_real : (i : ℝ) + (j : ℝ) + 1 < (n : ℝ) := by linarith
            have hij2_lt : i + j + 1 < n := by exact_mod_cast hij2_real
            have hij2 : i + j + 2 ≤ n := by omega
            refine ⟨(⟨n - 1 - i, by omega⟩, ⟨n - 1 - j, by omega⟩), ?_⟩
            exact mem_downGridPiece_of_bary T n hn i j hij2 hw1 hi_gt.le hj_gt.le hdiag.le

end SqHelpers

variable {n : ℕ} {T : Triangle ℝ ℝ²}

variable (n T) in
/-- A triangle is `n`-cuttable if it can be decomposed into `n` congruent triangles. -/
def IsCuttable : Prop :=
  ∃ Ts : Fin n → Triangle ℝ ℝ²,
    (∀ i j, (Ts i).points ≅ (Ts j).points) ∧
      Pairwise (fun i j ↦ Disjoint (Ts i).interior (Ts j).interior) ∧
      ⋃ i, (Ts i).closedInterior = T.closedInterior

/-- Every triangle is cuttable into any non-zero square number of congruent triangles. -/
protected lemma IsCuttable.sq (hn : n ≠ 0) : IsCuttable (n ^ 2) T := by
  let e : Fin (n ^ 2) ≃ Fin n × Fin n := (finProdFinEquiv.trans (finCongr (sq n).symm)).symm
  refine ⟨fun idx => sqGridPiece T n hn (e idx), ?_, ?_, ?_⟩
  · intro i j
    exact sqGridPiece_congruent T n hn (e i) (e j)
  · intro i j hij
    exact sqGridPiece_pairwise_disjoint T n hn (e.injective.ne hij)
  · rw [← sqGridPiece_union_closedInterior T n hn]
    exact e.surjective.iUnion_comp (fun ab => (sqGridPiece T n hn ab).closedInterior)


end Erdos633
