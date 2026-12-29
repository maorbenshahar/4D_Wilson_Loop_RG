module

public import CoreLean.WilsonLoop.Core.ChainFarMoment

/-!
# Decay through three links — Core `lem:chain-far`

## Main definitions

* `Numbers` collects bounds uniform in the domains and the depth of the sequence.
* `IsStep` separates supported inner rows from outer rows controlled on nearby blocks.
* `Decays` measures a site function against the common source.

## Main statement

`three_links` gives all three rates, including the row estimate before the final
summation for use in the Hölder estimate.

## Implementation notes

Each kernel uses its own distance. Only the output decay and the geometry of the
outer blocks use the common distance. The three sequences can have different
separations and block sizes.

## References

Core `eq:summation`, `lem:kept-anchors`(i), `lem:chain-far` (“The recursion”).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ChainFar

open SequenceIndex DomainSeq

/-- The uniform inputs in Core `lem:chain-far`. `radius` may be any fixed upper bound
on `C_d ε_c`. The block distance bound is in the common metric. -/
structure Numbers where
  δ₂ : ℝ
  δ₅ : ℝ
  δstar : ℝ
  radius : ℝ
  KH : ℝ
  Cav : ℝ
  width : ℝ
  /-- Joint field and gauge constant, for example `(1 + 16 C_gm) B₆`. -/
  response : ℝ
  δ₂_pos : 0 < δ₂
  δ₅_pos : 0 < δ₅
  star_pos : 0 < δstar
  radius_nonneg : 0 ≤ radius
  KH_nonneg : 0 ≤ KH
  Cav_nonneg : 0 ≤ Cav
  response_nonneg : 0 ≤ response

namespace Numbers

variable (Q : Numbers)

/-- The common rate `δ'' = min(δ₂, δ')`, Core `lem:chain-far`. -/
def rate : ℝ := min Q.δ₂ (min Q.δstar Q.δ₅)

theorem rate_pos : 0 < Q.rate := lt_min Q.δ₂_pos (lt_min Q.star_pos Q.δ₅_pos)

/-- A row constant at input rate `γ`, given preceding link constant `K`. -/
def rows (γ K : ℝ) : ℝ :=
  max (2 * Q.radius) (Q.Cav * ((16 * Q.KH + K) * Real.exp (γ * Q.width)))

theorem rows_nonneg (γ K : ℝ) : 0 ≤ Q.rows γ K :=
  (mul_nonneg zero_le_two Q.radius_nonneg).trans (le_max_left _ _)

/-- The next link constant after summation and the shift to the block centre. -/
def next (L : ℕ) (γ K : ℝ) : ℝ := Q.response * (linkMomentConst L γ * Q.rows γ K)

theorem next_nonneg (L : ℕ) (γ K : ℝ) : 0 ≤ Q.next L γ K :=
  mul_nonneg Q.response_nonneg (mul_nonneg (linkMomentConst_nonneg _ _) (Q.rows_nonneg _ _))

/-- `K₃` in the proof of `lem:chain-far`. -/
def K₃ (L : ℕ) : ℝ := Q.next L (Q.rate / 2) 0

/-- `K₂` in the proof of `lem:chain-far`. -/
def K₂ (L : ℕ) : ℝ := Q.next L (Q.rate / 4) (Q.K₃ L)

/-- `K₁` in the proof of `lem:chain-far`. Its arguments are independent of the volume. -/
def K₁ (L : ℕ) : ℝ := Q.next L (Q.rate / 8) (Q.K₂ L)

end Numbers

variable {S : Scales} {N e R : ℕ} {he : e ≤ S.mT} [NeZero R]
  {D : DomainSeq S e he R} {s : Source S} {Q : Numbers}
  {b : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}
  {prev curr H : Site S.size → ℝ} {γ K : ℝ}

/-- Decay from the common set in Core `lem:chain-far`, for every nonnegative lower
bound on the distance to it. -/
def Decays (s : Source S) (γ K : ℝ) (f : Site S.size → ℝ) : Prop :=
  ∀ x t, 0 ≤ t → s.Far x t → f x ≤ K * Real.exp (-γ * t)

/-- The input for one step in the recursion of Core `lem:chain-far`.
`b` is the difference of the rows, `prev` and `curr` the two successive field and
gauge errors. `H` is the size of the move. Only sites on the outer patches need
the estimate of `lem:kept-anchors`(i). Cut bonds count as inner bonds. -/
structure IsStep (Q : Numbers) (s : Source S) (D : DomainSeq S e he R)
    (b : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) (prev curr H : Site S.size → ℝ) : Prop where
  distance : ∀ x z, s.d x z ≤ D.siteDist x z
  size : S.L ≤ R * S.L ^ e
  separation : summationR1 S.L (1 / 2) (Q.rate / 8) ≤ ((R * S.L ^ e : ℕ) : ℝ)
  data : ∀ c, b c = 0 ∨ (D.lbondCentre c ∈ s.Z ∧ ‖b c‖ ≤ 2 * Q.radius) ∨
    ∃ Y : Set (Site S.size), (∀ z ∈ Y, s.d (D.lbondCentre c) z ≤ Q.width) ∧
      (∀ z ∈ Y, ∀ t, 0 ≤ t → s.Far z t → H z ≤ 16 * Q.KH * Real.exp (-(Q.δ₅ / 2) * t)) ∧
      ∀ t, 0 ≤ t → (∀ z ∈ Y, H z + prev z ≤ t) → ‖b c‖ ≤ Q.Cav * t
  estimate : ∀ x, curr x ≤ Q.response * D.linkMoment Q.δ₂ b x

/-- Zero data and zero fields are compatible with the step at every admissible
separation, including when the common source is empty. -/
theorem isStep_zero (hd : ∀ x z, s.d x z ≤ D.siteDist x z) (hL : S.L ≤ R * S.L ^ e)
    (hr : summationR1 S.L (1 / 2) (Q.rate / 8) ≤ ((R * S.L ^ e : ℕ) : ℝ)) :
    IsStep (N := N) Q s D 0 0 0 0 where
  distance := hd
  size := hL
  separation := hr
  data _ := .inl rfl
  estimate _ := mul_nonneg Q.response_nonneg
    (RetainedVariational.retainedComparisonMoment_nonneg _ _ _ _ _)

/-- The common estimate for the two kinds of rows in `lem:chain-far`. The bound on the
distance across the patch costs only a constant. -/
theorem IsStep.rows_le (h : IsStep Q s D b prev curr H) (hp : Decays s γ K prev)
    (hK : 0 ≤ K) (hγ : 0 < γ) (hu : γ ≤ Q.rate / 2)
    (c : LBond D.toSeqDom) (t : ℝ) (ht : 0 ≤ t) (hz : s.Far (D.lbondCentre c) t) :
    ‖b c‖ ≤ Q.rows γ K * Real.exp (-γ * t) := by
  rcases h.data c with h₀ | ⟨hc, hsize⟩ | ⟨Y, hY, hH, ho⟩
  · rw [h₀, norm_zero]
    exact mul_nonneg (Q.rows_nonneg _ _) (Real.exp_nonneg _)
  · obtain rfl : t = 0 := le_antisymm ((hz _ hc).trans_eq (s.self _)) ht
    rw [mul_zero, Real.exp_zero, mul_one]
    exact hsize.trans (le_max_left _ _)
  let u := max 0 (t - Q.width)
  have hu₀ : 0 ≤ u := le_max_left _ _
  have ha : 0 ≤ 16 * Q.KH := mul_nonneg (by norm_num) Q.KH_nonneg
  have hd : γ ≤ Q.δ₅ / 2 := hu.trans (by
    unfold Numbers.rate
    gcongr
    exact (min_le_right _ _).trans (min_le_right _ _))
  have houter : ‖b c‖ ≤ Q.Cav * ((16 * Q.KH + K) * Real.exp (-γ * u)) := by
    refine ho _ (mul_nonneg (add_nonneg ha hK) (Real.exp_nonneg _)) fun z hzy ↦ ?_
    have hzu := hz.shift (hY z hzy)
    rw [add_mul]
    exact add_le_add ((hH z hzy u hu₀ hzu).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (neg_le_neg hd) hu₀)) ha)) (hp z u hu₀ hzu)
  refine houter.trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)))
  rw [mul_assoc Q.Cav, mul_assoc (16 * Q.KH + K), ← Real.exp_add]
  have he := mul_le_mul_of_nonneg_left (show t - Q.width ≤ u from le_max_right _ _) hγ.le
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (by linarith only [he])) (add_nonneg ha hK)) Q.Cav_nonneg

/-- One halving of the rate by `eq:summation` in Core `lem:chain-far`. -/
theorem IsStep.decay (h : IsStep Q s D b prev curr H) (hp : Decays s γ K prev)
    (hK : 0 ≤ K) (hl : Q.rate / 8 ≤ γ) (hu : γ ≤ Q.rate / 2) :
    Decays s (γ / 2) (Q.next S.L γ K) curr := by
  have hr := Q.rate_pos
  have hγ : 0 < γ := by linarith
  have hδ : γ ≤ Q.δ₂ := (hu.trans (half_le_self hr.le)).trans (min_le_left _ _)
  have hs := (summationR1_anti_of_mul_le S.L_pos
    (by positivity : 0 < 1 / 2 * (Q.rate / 8))
    (mul_le_mul_of_nonneg_left hl (by norm_num : (0 : ℝ) ≤ 1 / 2))).trans h.separation
  intro x t _ ht
  have hm := linkMoment_le_of_decay hγ hδ (Q.rows_nonneg γ K) h.size hs h.distance
    (h.rows_le hp hK hγ hu) ht
  exact (h.estimate x).trans ((mul_le_mul_of_nonneg_left hm Q.response_nonneg).trans_eq
    (mul_assoc _ _ _).symm)

/-- **The three links** of Core `lem:chain-far`. The order of evaluation is 3, 2, 1.
At link 3 there is no preceding field or gauge error. The last row bound also feeds
`holderNorm_sub_le_of_decay` with `γ = δ'' / 8`. -/
theorem three_links {e₂ e₃ R₂ R₃ : ℕ} {he₂ : e₂ ≤ S.mT} {he₃ : e₃ ≤ S.mT}
    [NeZero R₂] [NeZero R₃] {D₂ : DomainSeq S e₂ he₂ R₂} {D₃ : DomainSeq S e₃ he₃ R₃}
    {b₂ : LBond D₂.toSeqDom → Matrix (Fin N) (Fin N) ℂ}
    {b₃ : LBond D₃.toSeqDom → Matrix (Fin N) (Fin N) ℂ}
    {f₁ f₂ f₃ H₁ H₂ H₃ : Site S.size → ℝ}
    (h₃ : IsStep Q s D₃ b₃ 0 f₃ H₃) (h₂ : IsStep Q s D₂ b₂ f₃ f₂ H₂)
    (h₁ : IsStep Q s D b f₂ f₁ H₁) :
    Decays s (Q.rate / 4) (Q.K₃ S.L) f₃ ∧ Decays s (Q.rate / 8) (Q.K₂ S.L) f₂ ∧
      Decays s (Q.rate / 16) (Q.K₁ S.L) f₁ ∧
      ∀ c t, 0 ≤ t → s.Far (D.lbondCentre c) t →
        ‖b c‖ ≤ Q.rows (Q.rate / 8) (Q.K₂ S.L) * Real.exp (-(Q.rate / 8) * t) := by
  have hr := Q.rate_pos
  have h₀ : Decays s (Q.rate / 2) 0 0 := by simp [Decays]
  have a := h₃.decay h₀ le_rfl (by linarith) le_rfl
  rw [show Q.rate / 2 / 2 = Q.rate / 4 by ring] at a
  have b' := h₂.decay a (Q.next_nonneg _ _ _) (by linarith) (by linarith)
  rw [show Q.rate / 4 / 2 = Q.rate / 8 by ring] at b'
  have c := h₁.decay b' (Q.next_nonneg _ _ _) le_rfl (by linarith)
  rw [show Q.rate / 8 / 2 = Q.rate / 16 by ring] at c
  exact ⟨a, b', c, h₁.rows_le b' (Q.next_nonneg _ _ _) (by positivity) (by linarith)⟩

end CoreLean.WilsonLoop.ChainFar
