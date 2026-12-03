import FormalConjectures.ErdosProblems.«91»

/-! Shorter proof of `Erdos91.erdos_91.test.wheelSeven_optimal` via a symmetric rank-6
bilinear identity for planar two-distance sets and squared-distance injection onto `{4, 12, 16}`. -/

open Finset EuclideanGeometry

namespace OMA.W7

def z : Fin 7 → ℤ × ℤ
  | 0 => (2, 1) | 1 => (4, 1) | 2 => (3, 2) | 3 => (1, 2)
  | 4 => (0, 1) | 5 => (1, 0) | 6 => (3, 0)

noncomputable def pt (i : Fin 7) : ℝ² := !₂[(z i).1 / 2, (z i).2 * Real.sqrt 3 / 2]

def sq4 (i j : Fin 7) : ℤ := ((z i).1 - (z j).1) ^ 2 + 3 * ((z i).2 - (z j).2) ^ 2

lemma wheel_eq : Erdos91.wheelSeven = univ.image pt := by
  rw [show (univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} by decide]
  simp only [image_insert, image_singleton]
  norm_num [Erdos91.wheelSeven, pt, z, mul_comm (2 : ℝ)]

lemma pt_inj : Function.Injective pt := fun i j e =>
  (by decide : ∀ i j : Fin 7, z i = z j → i = j) i j
    (Prod.ext (by simpa [pt] using congrArg (· 0) e) (by simpa [pt] using congrArg (· 1) e))

lemma dist_sq4 (i j : Fin 7) : 4 * dist (pt i) (pt j) ^ 2 = sq4 i j := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [pt, sq4, Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_add,
    Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_ofNat]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

lemma lower (A : Finset ℝ²) (hc : A.card = 7) : 3 ≤ distinctDistances A := by
  classical
  by_contra! hsmall
  have h2 : (distanceSet A).card ≤ 2 := by unfold distinctDistances at hsmall; omega
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < A.card)
  let r := dist x y
  have hr : 0 < r := dist_pos.mpr hxy
  have hrA : r ∈ distanceSet A := mem_image.mpr ⟨(x, y), mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩
  have hle1 : ((distanceSet A).erase r).card ≤ 1 := by rw [card_erase_of_mem hrA]; omega
  obtain ⟨u, hu, hcov⟩ : ∃ u > 0, ∀ t ∈ distanceSet A, t = r ∨ t = u := by
    rcases ((distanceSet A).erase r).eq_empty_or_nonempty with he | ⟨u, hu⟩
    · exact ⟨r, hr, fun t ht => .inl (by_contra fun hne => notMem_empty t (he ▸ mem_erase.mpr ⟨hne, ht⟩))⟩
    · obtain ⟨_, huA⟩ := mem_erase.mp hu
      obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.mp huA
      refine ⟨_, dist_pos.mpr (mem_offDiag.mp hpq).2.2, fun t ht => ?_⟩
      by_cases htr : t = r
      · exact .inl htr
      · exact .inr (card_le_one.mp hle1 _ (mem_erase.mpr ⟨htr, ht⟩) _ hu)
  let a := r ^ 2; let b := u ^ 2
  let d (p : A) : ℝ := p.1 0 ^ 2 + p.1 1 ^ 2
  let v (p : A) : Fin 6 → ℝ := ![1, p.1 0, p.1 1, p.1 0 ^ 2, p.1 0 * p.1 1, p.1 1 ^ 2]
  let w (p : A) : Fin 6 → ℝ :=
    ![d p ^ 2 - (a + b) * d p + a * b / 2, (a + b - 4 * d p) * p.1 0,
      (a + b - 4 * d p) * p.1 1, 3 * p.1 0 ^ 2 + p.1 1 ^ 2, 4 * p.1 0 * p.1 1,
      p.1 0 ^ 2 + 3 * p.1 1 ^ 2]
  obtain ⟨c, hc0, p₀, hp₀⟩ := Fintype.not_linearIndependent_iff.1 fun hl : LinearIndependent ℝ v => by
    have := hl.fintype_card_le_finrank; simp [hc] at this
  have hv (k : Fin 6) : ∑ p : A, c p * v p k = 0 := by
    simpa [Finset.sum_apply] using congrFun hc0 k
  let K (p q : A) : ℝ :=
    ((p.1 0 - q.1 0) ^ 2 + (p.1 1 - q.1 1) ^ 2 - a) *
      ((p.1 0 - q.1 0) ^ 2 + (p.1 1 - q.1 1) ^ 2 - b)
  have hK (p q : A) : K p q = ∑ k : Fin 6, (v p k * w q k + w p k * v q k) := by
    simp [K, v, w, d, Fin.sum_univ_six]; ring
  have hzero : ∑ p : A, ∑ q : A, c p * c q * K p q = 0 := by
    have hbil (f g : A → ℝ) : (∑ p, ∑ q, c p * c q * (f p * g q)) =
        (∑ p, c p * f p) * (∑ q, c q * g q) := by
      rw [sum_mul]; refine sum_congr rfl fun p _ => ?_
      rw [mul_sum]; exact sum_congr rfl fun q _ => by ring
    trans ∑ k : Fin 6, ∑ p : A, ∑ q : A, c p * c q * (v p k * w q k + w p k * v q k)
    · symm; rw [sum_comm]; refine sum_congr rfl fun p _ => ?_
      rw [sum_comm]; exact sum_congr rfl fun q _ => by rw [hK, mul_sum]
    · refine sum_eq_zero fun k _ => ?_
      simp_rw [mul_add, sum_add_distrib]
      rw [hbil (v · k) (w · k), hbil (w · k) (v · k), hv k]; ring
  have hdiag (p q : A) : K p q = if p = q then a * b else 0 := by
    split_ifs with hpq
    · subst hpq; simp [K]
    · have hmem : dist p.1 q.1 ∈ distanceSet A := mem_image.mpr
        ⟨(p.1, q.1), mem_offDiag.mpr ⟨p.2, q.2, fun e => hpq (Subtype.ext e)⟩, rfl⟩
      have hdsq : (p.1 0 - q.1 0) ^ 2 + (p.1 1 - q.1 1) ^ 2 = dist p.1 q.1 ^ 2 := by
        rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [Real.dist_eq, sq_abs]
      rcases hcov _ hmem with e | e <;> simp [K, hdsq, e, a, b]
  have hab : 0 < a * b := mul_pos (sq_pos_of_pos hr) (sq_pos_of_pos hu)
  have hpos : 0 < ∑ p : A, ∑ q : A, c p * c q * K p q := by
    simp_rw [hdiag, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
    exact sum_pos' (fun p _ => mul_nonneg (mul_self_nonneg (c p)) hab.le)
      ⟨p₀, mem_univ _, mul_pos (mul_self_pos.mpr hp₀) hab⟩
  linarith

end OMA.W7

open OMA.W7 in
theorem OMA.solution : type_of% @Erdos91.erdos_91.test.wheelSeven_optimal := by
  classical
  have hc : Erdos91.wheelSeven.card = 7 := by rw [wheel_eq, card_image_of_injective _ pt_inj]; simp
  refine ⟨hc, le_antisymm ?_ (Nat.sInf_le ⟨_, hc, rfl⟩)⟩
  refine le_trans (b := 3) ?_ (le_csInf ⟨_, Erdos91.wheelSeven, hc, rfl⟩ ?_)
  · change (distanceSet Erdos91.wheelSeven).card ≤ 3
    have hinj : Set.InjOn (fun t : ℝ => 4 * t ^ 2) (distanceSet Erdos91.wheelSeven) := by
      rintro x hx y hy (h : 4 * x ^ 2 = 4 * y ^ 2)
      obtain ⟨⟨p₁, q₁⟩, _, rfl⟩ := mem_image.mp hx
      obtain ⟨⟨p₂, q₂⟩, _, rfl⟩ := mem_image.mp hy
      nlinarith [dist_nonneg (x := p₁) (y := q₁), dist_nonneg (x := p₂) (y := q₂)]
    rw [← card_image_of_injOn hinj]
    have hcases : ∀ i j : Fin 7, i ≠ j → sq4 i j = 4 ∨ sq4 i j = 12 ∨ sq4 i j = 16 := by decide
    refine (card_le_card (t := {4, 12, 16}) fun s hs => ?_).trans card_le_three
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.mp ht
    obtain ⟨hp, hq, hne⟩ := mem_offDiag.mp hpq
    rw [wheel_eq] at hp hq
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    obtain ⟨j, _, rfl⟩ := mem_image.mp hq
    rw [dist_sq4]
    rcases hcases i j (fun h => hne (congrArg pt h)) with h | h | h <;> simp [h]
  · rintro _ ⟨A, hA, rfl⟩
    exact lower A hA
