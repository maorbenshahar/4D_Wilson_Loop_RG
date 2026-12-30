module

public import CoreLean.WilsonLoop.Core.StepRelativeRate
public import CoreLean.WilsonLoop.Core.TreatedCoupling
public import CoreLean.WilsonLoop.Proof.StepDensity
public import CoreLean.WilsonLoop.Proof.TrivialTermLowerBound

/-!
# The second family and the uncollected terms — Core `eq:theorem-two`

## Main definitions and statements

* `DensityCouplings.HasSecondRegularValues` states the last two estimates of Core
  `thm:inductive`(iii) at a configuration. `CoreTerm.HasSecondRegularValues` requires them
  at the backgrounds where the test function does not vanish.
* `CoreTerm.HasSecondRegularValues.hasRemainingRegularBound` sums these estimates for a
  label without large fields, with a constant independent of the order.
* `CoreTerm.IsDensityTerm.regularPart_eq_of_ne_zero` recovers the regular part from the
  integrand. `CoreTerm.hasRemainingRegularBound_of_regularPart_eq` transfers the bound
  to other shared data using the first-family estimates for both sets of data.

## Implementation notes

The density constants give the bounds on both families. The term action specifies the
uncollected domains and their terms. The two clauses count different sets of cells.
On the full torus both counts reduce to the size of the last layer.

## References

Core `eq:density`, `eq:theorem-two`, the remark after `def:relative-factor` and the proof of
[WL] `prop:large-field-weight`, in particular `eq:trivial-term-lower`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.WilsonLoop

variable {N n : ℕ} {C : CubeSystem} {ℓ : Label C n} {P : Type*} {T : TermAction N C P}

open Classical in
/-- The uncollected domains in the inner region of `Λ_j` that meet `Ω`, as in the last
clause of Core `eq:theorem-two`. -/
def TermAction.rDomainsMeeting (T : TermAction N C P) (ℓ : Label C n) (j : ℕ) (hj : j ≤ C.k)
    (Ω : Finset (Site C.size)) : Finset (Finset (C.pi j hj).Idx) :=
  ((Cubes.domains (C.pi j hj).num).filter fun X ↦
    (C.pi j hj).unionSites X ⊆ ℓ.innerΛ j hj ∧ X ∉ T.collected j hj).filter fun X ↦
      ¬ Disjoint ((C.pi j hj).unionSites X) Ω

/-- Every domain meets the torus, so Core `eq:theorem-two` counts exactly the domains
of the corresponding scale of `TermAction.rPart` (Core `def:density`(iii)). -/
@[simp] theorem TermAction.rDomainsMeeting_univ (j : Fin n) :
    T.rDomainsMeeting ℓ (j + 1) (ℓ.succ_le_k j) univ = T.rDomains ℓ j := by
  classical
  unfold rDomainsMeeting rDomains
  refine filter_true_of_mem fun X hX ↦ ?_
  rw [not_disjoint_iff_nonempty_inter, inter_univ, CubeGrid.unionSites_nonempty]
  exact (Cubes.mem_domains.1 (mem_filter.1 hX).1).nonempty

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {c : DensityConstants C G} {D D₀ : DensityCouplings N C} {a : ℂ} {hG : G.LieInput}
  {ĝ : ℕ → ℝ} {E₁ : ℝ} {U : Config N C.size} {t : CoreTerm C G n}

/-- The second and third clauses of Core `eq:theorem-two` at `U`. The second family
includes its counterterm and counts cells meeting the enlargement of `Ω`. The `𝐑`-terms
count layer points in `Ω` itself. Both estimates use the same reference couplings `ĝ`. -/
def DensityCouplings.HasSecondRegularValues (D : DensityCouplings N C) (ℓ : Label C n)
    (a : ℂ) (hG : G.LieInput) (c : DensityConstants C G) (T : TermAction N C P)
    (ĝ : ℕ → ℝ) (E₁ : ℝ) (U : Config N C.size) : Prop :=
  ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → ∀ (Ω : Finset (Site C.size)) (φ : Site C.size → ℝ),
    ℓ.IsValueRegion j hj Ω → C.IsRegionCutoff j hj Ω φ →
      ‖(∑ z ∈ (C.cells j hj).pointsIn Ω,
            ((D.Ec j hj).sumIn a hG (ℓ.Λ j) U z - (D.Ec j hj).sumIn a hG (ℓ.Λ j) 1 z)) -
          (D.βc j : ℂ) * weightedAction φ U‖ ≤
        E₁ * (ĝ j ^ 2)⁻¹ * c.Ec j * ∑ i ∈ univ.filter fun i : Fin (n + 1) ↦ j ≤ i,
          (ℓ.toDomainSeq.layerCellCount ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le)
            ((C.r j hj).enlargeSites 1 Ω) : ℝ) ∧
      ‖∑ X ∈ T.rDomainsMeeting ℓ j hj Ω,
          (T.R j hj X (PairOn.ofCurrent a hG _ U) -
            T.R j hj X (PairOn.ofCurrent a hG _ 1))‖ ≤
        E₁ * (ĝ j ^ 2)⁻¹ * c.ϱ j * ∑ i ∈ univ.filter fun i : Fin (n + 1) ↦ j ≤ i,
          (ℓ.toDomainSeq.layerCount ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le) Ω : ℝ)

/-- The last two estimates of Core `thm:inductive`(iii) at every background of the
term on the history set where the test function does not vanish. -/
def CoreTerm.HasSecondRegularValues (t : CoreTerm C G n) (c : DensityConstants C G)
    (D : DensityCouplings N C) (ĝ : ℕ → ℝ) (E₁ : ℝ) : Prop :=
  ∀ x ∈ t.history, t.testFunction c x ≠ 0 →
    D.HasSecondRegularValues t.label (C.spacing 0) c.hG c t.action ĝ E₁ (t.backgroundConfig x)

/-- The sum of the layer counts in Core `eq:theorem-two` on the full torus without
large fields. Only the last layer contributes, for any starting scale up to `n`. -/
theorem Label.NoLargeFields.sum_layerCount_univ (h : ℓ.NoLargeFields) {j : ℕ} (hj : j ≤ n) :
    ∑ i ∈ univ.filter fun i : Fin (n + 1) ↦ j ≤ i,
      (ℓ.toDomainSeq.layerCount ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le) univ : ℝ) =
        (C.cellNum n : ℝ) ^ 4 := by
  rw [sum_eq_single (Fin.last n)]
  · rw [h.layerCount_univ (Nat.lt_succ_iff.1 (Fin.last n).2), Fin.val_last, ite_eq_left rfl,
      Nat.cast_pow]
  · intro i _ hi
    have hin : (i : ℕ) ≠ n := fun e ↦ hi (Fin.ext e)
    rw [h.layerCount_univ (Nat.lt_succ_iff.1 i.2), ite_eq_right hin, Nat.cast_zero]
  · exact fun hn ↦ (hn (mem_filter.2 ⟨mem_univ _, hj⟩)).elim

/-- Sum the last two estimates of Core `eq:theorem-two` over all scales on the torus,
as in [WL] `eq:trivial-term-lower`. The counterterm uses the actual cutoffs of the term. -/
theorem TermAction.norm_secondRegularPart_add_rPart_le_of_noLargeFields
    (hv : D.HasSecondRegularValues ℓ a hG c T ĝ E₁ U) (h : ℓ.NoLargeFields)
    (hφ : ℓ.AreCutoffs T.cutoff) :
    ‖T.secondRegularPart D ℓ a hG U + T.rPart ℓ a hG U‖ ≤
      E₁ * (∑ j ∈ Icc 1 n, (ĝ j ^ 2)⁻¹ * (c.Ec j + c.ϱ j)) * (C.cellNum n : ℝ) ^ 4 := by
  rw [secondRegularPart, rPart, ← sum_add_distrib, ← Ico_succ_right_eq_Icc,
    sum_Ico_eq_sum_range, show Order.succ n - 1 = n by rfl,
    ← Fin.sum_univ_eq_sum_range, mul_sum, sum_mul]
  refine (norm_sum_le _ _).trans <| sum_le_sum fun j _ ↦ ?_
  have hi := h.innerΛ_eq_univ j.isLt (ℓ.succ_le_k j)
  have he : (C.r (j + 1) (ℓ.succ_le_k j)).enlargeSites 1 univ = univ :=
    eq_univ_of_forall fun _ ↦ CubeGrid.subset_enlargeSites _ _ _ (mem_univ _)
  have hcut := Label.isCutoff_iff_isCutoffBetween.1
    (hφ (j + 1) (ℓ.succ_le_k j) (Nat.succ_pos _) j.isLt)
  rw [hi, h.Λ_eq_univ j.isLt] at hcut
  obtain ⟨hc, hr⟩ := hv (j + 1) (ℓ.succ_le_k j) (Nat.succ_pos _) j.isLt univ (T.cutoff (j + 1))
    (.inl hi.symm) (by rwa [CubeSystem.IsRegionCutoff, he])
  rw [he] at hc
  simp only [DomainSeq.layerCellCount_eq_layerCount _ _ CubeGrid.isUnion_univ,
    h.sum_layerCount_univ j.isLt] at hc
  rw [rDomainsMeeting_univ, h.sum_layerCount_univ j.isLt] at hr
  rw [hi, Nat.add_comm 1]
  exact (norm_add_le _ _).trans ((add_le_add hc hr).trans_eq (by ring))

variable {K : DensityConstructionConstants} {s : StepNumbers} {A : ThresholdData}

/-- The uniform scale sum in the remark after Core `def:relative-factor`. The powers of
the reference coupling left by the two estimates are `κ₀ - 6` and `κ₀ - 2`. -/
theorem DensityConstants.IsConstructionConstants.sum_inv_sq_mul_Ec_add_ϱ_le
    (hc : c.IsConstructionConstants K s.ĝ) (hs : s.IsAdmissible A C)
    (hγ : A.γ ≤ 1) (hn : n ≤ C.k) :
    ∑ j ∈ Icc 1 n, (s.ĝ j ^ 2)⁻¹ * (c.Ec j + c.ϱ j) ≤
      K.terms.Ec₀ * scaleSum A.cg (K.terms.κ₀ - 6) + scaleSum A.cg (K.terms.κ₀ - 2) := by
  have hpow : ∀ j ∈ Icc 1 n, (s.ĝ j ^ 2)⁻¹ * (c.Ec j + c.ϱ j) =
      K.terms.Ec₀ * s.ĝ j ^ (K.terms.κ₀ - 6) + s.ĝ j ^ (K.terms.κ₀ - 2) := by
    intro j hj
    have hjk := (mem_Icc.1 hj).2.trans hn
    have hg := hs.ĝ_pos j hjk
    rw [hc.Ec_eq j hjk, hc.ϱ_eq j hjk, TermConstants.Ec,
      show K.terms.κ₀ - 6 = K.terms.κ₀ - 4 - 2 by ring,
      Real.rpow_sub hg (K.terms.κ₀ - 4) 2, Real.rpow_sub hg K.terms.κ₀ 2, Real.rpow_two]
    ring
  rw [sum_congr rfl hpow, sum_add_distrib, ← mul_sum]
  have hκ := K.terms.eight_lt_κ₀
  exact add_le_add
    (mul_le_mul_of_nonneg_left (hs.sum_rpow_le hγ (by linarith only [hκ]) hn)
      K.terms.Ec₀_pos.le)
    (hs.sum_rpow_le hγ (by linarith only [hκ]) hn)

/-- The second family with its counterterm and the uncollected terms cost a constant
per site of the last layer, uniformly in the order ([WL] `prop:large-field-weight`,
`eq:trivial-term-lower`, Core `eq:theorem-two`). -/
theorem CoreTerm.HasSecondRegularValues.hasRemainingRegularBound
    (hv : t.HasSecondRegularValues c D s.ĝ E₁) (h : t.label.NoLargeFields)
    (hφ : t.label.AreCutoffs t.action.cutoff) (hE : 0 ≤ E₁)
    (hc : c.IsConstructionConstants K s.ĝ) (hs : s.IsAdmissible A C) (hγ : A.γ ≤ 1) :
    t.HasRemainingRegularBound c D
      (E₁ * (K.terms.Ec₀ * scaleSum A.cg (K.terms.κ₀ - 6) + scaleSum A.cg (K.terms.κ₀ - 2))) := by
  intro x hx hχ
  refine (TermAction.norm_secondRegularPart_add_rPart_le_of_noLargeFields
    (hv x hx hχ) h hφ).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hc.sum_inv_sq_mul_Ec_add_ϱ_le hs hγ t.label.ord_le) hE)
    (by positivity)

namespace CoreTerm

variable {S S₀ : DensitySpaces N C} {x : t.Field}

/-- The real exponent in Core `eq:density` on the history set wherever the test function
does not vanish (Core `thm:inductive`, “Real terms”). -/
theorem IsDensityTerm.im_exponent_eq_zero (ht : t.IsDensityTerm c D S)
    (hD : D.IsRealOnReal G (S.regularPairs c) S.derived n)
    (hx : x ∈ t.history) (hχ : t.testFunction c x ≠ 0) :
    (t.exponent c D x).im = 0 := by
  have hb := ht.backgroundIn x hx hχ
  have ha : ((C.spacing 0 : ℝ) : ℂ).im = 0 := Complex.ofReal_im _
  have hU := t.isGField_backgroundConfig x
  have hF := ht.fluct_mem x hx
  have hB := ht.boundaryField_mem x hx
  rw [exponent, Complex.add_im, TermAction.im_eval_eq_zero hD ht.real ha hU hF hB hb,
    TermAction.im_relicPart_eq_zero ht.real ha hU hF hB hb.relic, add_zero]

/-- The integrand of Core `eq:density` determines the regular part for any label at
fields with nonzero weight and test function. The data need only agree on the couplings
up to the order of the term. The remaining parts of [WL] `eq:effective-action` and the
relic terms are fixed by the term itself. -/
theorem IsDensityTerm.regularPart_eq_of_ne_zero (ht : t.IsDensityTerm c D S)
    (ht₀ : t.IsDensityTerm c D₀ S₀)
    (hD : D.IsRealOnReal G (S.regularPairs c) S.derived n)
    (hD₀ : D₀.IsRealOnReal G (S₀.regularPairs c) S₀.derived n)
    (hg : ∀ j ≤ n, D.coupling j = D₀.coupling j)
    (hx : x ∈ t.history) (hw : (t.weight x : ℝ) * t.testFunction c x ≠ 0) :
    t.action.regularPart D t.label (C.spacing 0) c.hG (t.backgroundConfig x) =
      t.action.regularPart D₀ t.label (C.spacing 0) c.hG (t.backgroundConfig x) := by
  have hi := (ht.integrand_eq_of_mem hx).symm.trans (ht₀.integrand_eq_of_mem hx)
  unfold coreIntegrand at hi
  have he := congrArg norm (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hw) hi)
  rw [Complex.norm_exp, Complex.norm_exp] at he
  have hχ := right_ne_zero_of_mul hw
  have heq : t.exponent c D x = t.exponent c D₀ x := Complex.ext (Real.exp_injective he)
    ((ht.im_exponent_eq_zero hD hx hχ).trans (ht₀.im_exponent_eq_zero hD₀ hx hχ).symm)
  simpa only [exponent, TermAction.eval, funext (invCouplingSq_congr hg t.action.cutoff),
    add_left_inj, sub_left_inj, add_right_inj] using heq

/-- Transfer the remaining bound of [WL] `eq:trivial-term-lower` between data with the
same regular part. The price is the sum of the first-family bounds in Core
`eq:theorem-two`, with possibly different constants and exponents. -/
theorem hasRemainingRegularBound_of_regularPart_eq {B E b E₀ b₀ : ℝ}
    (h : t.label.NoLargeFields) (hφ : t.label.AreCutoffs t.action.cutoff)
    (hr : t.HasRemainingRegularBound c D₀ B) (hv : t.HasRegularValues c D E b)
    (hv₀ : t.HasRegularValues c D₀ E₀ b₀) (hE : 0 ≤ E) (hb : 0 < b)
    (hE₀ : 0 ≤ E₀) (hb₀ : 0 < b₀)
    (heq : ∀ x ∈ t.history, t.testFunction c x ≠ 0 →
      t.action.regularPart D t.label (C.spacing 0) c.hG (t.backgroundConfig x) =
        t.action.regularPart D₀ t.label (C.spacing 0) c.hG (t.backgroundConfig x)) :
    t.HasRemainingRegularBound c D
      (B + E₀ * (1 - (C.L : ℝ) ^ (-b₀))⁻¹ + E * (1 - (C.L : ℝ) ^ (-b))⁻¹) := by
  intro x hx hχ
  have he := congrArg (· + t.action.rPart t.label (C.spacing 0) c.hG (t.backgroundConfig x))
    (heq x hx hχ)
  rw [TermAction.regularPart_eq_firstRegularPart_add_secondRegularPart,
    TermAction.regularPart_eq_firstRegularPart_add_secondRegularPart, add_assoc, add_assoc,
    add_comm (t.action.firstRegularPart D₀ _ _ _ _)] at he
  rw [← sub_eq_iff_eq_add'.2 he.symm, add_mul, add_mul]
  refine (norm_sub_le _ _).trans <| add_le_add ?_ ((hv x hx hχ).norm_firstRegularPart_le h hφ hE hb)
  exact (norm_add_le _ _).trans (add_le_add (hr x hx hχ)
    ((hv₀ x hx hχ).norm_firstRegularPart_le h hφ hE₀ hb₀))

end CoreTerm

end CoreLean.WilsonLoop
