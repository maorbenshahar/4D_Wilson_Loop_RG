module

public import CoreLean.WilsonLoop.Core.ThroughAssemblySteps
public import CoreLean.WilsonLoop.Core.BaseCurrent

/-!
# The field of the last operation in a prefix

## Main statements

* `LinkAt.factor` bounds the third link in each test after the last reset.
* `Test.product` constructs the product for the frame before the axial change.

## Implementation notes

The last step uses the identity gauge. Only the strictly earlier changes of
gauge require two extra steps in the older domain. On the first condition
the centre can therefore be anywhere in the later domain.

## References

Core `prop:chain-excess`, `prop:membership-through`, `eq:through-product`,
`eq:through-field`, `eq:nested-links`, `eq:excess-hypothesis`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticeKappa SmallFieldBlocks Transports

variable {N R : ℕ} {G : GaugeGroup N} {C : CubeSystem} {𝔫 : StageNumbers C G}
  {T : ThroughFormation} {D : T.Geometry 𝔫.toBoundaryParams R}
  {i s r : Fin (R + 1)} {ν : FlowNumbers}
  {x : Site C.size} {a b : ℝ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace ThroughFormation.Geometry

variable [NeZero N] [CompactSpace G.carrier] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {A Aℝ : Set E} {O : ∀ j, D.Operation E j} {p : E} {g : ∀ j, (D.level j).Grids}
  {K Cfl B Ktp δ v σ : ℝ} {ρ : EvaluationRadii}
  {J : ∀ _ : Fin (R + 1), E → Form1 N C.size}

local notation "𝔟" => StageNumbers.toBoundaryParams 𝔫

/-- The three links of one operation at one parameter. The excess used in
`prop:membership-moves` is a common envelope, capped by the near source.
It can be taken equal to the pointwise minimum for a singleton family. -/
structure LinkAt (g : (D.level i).Grids) (ν : FlowNumbers) (K Cfl : ℝ)
    (O : D.Operation E i) (Y : Form1 N C.size) where
  op : ROperationParams
  operation : op.toOperationParams = T.P i
  old : (D.level i).term.AreSmallOld op.toOperationParams (D.level i).components
  Z : (D.level i).term.ChainCentre G
  Λ₁ : LinkObjects N C.toScales G
  Λ₂ : LinkObjects N C.toScales G
  Λ₃ : LinkObjects N C.toScales G
  stage : ChainStageData (D.level i).term
  params : MoveExcessParams
  ϑcol : ℝ
  ϑf : ℝ
  ϑ : ℝ
  Cl : ℝ
  cg : ℝ
  Cβ : ℝ → ℝ
  t : ℝ
  ϑ₆ : ℝ
  based : old.IsBasedLinkChain D.large 𝔫 (𝔟).hr (𝔟).hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ
    g.first g.second g.third Z Λ₁ Λ₂ Λ₃ t
  rows : old.HasRefinedLinkSources D.large 𝔫 ν g.first g.second g.third Z Λ₁ Λ₂ Λ₃ stage params K
  base : Z.base = O.U
  field : Λ₁.field = Y
  one : 1 ≤ K
  coeff : thirdLinkConst C.L ν.rate Cfl Cl (Cβ ν.βd) ≤ K
  nonneg : 0 ≤ Cβ ν.βd
  exponent : ν.βd ∈ Set.Ioc (0 : ℝ) 1
  log₂ : (old.secondSetting 𝔟 D.large
    ((C.pi (T.n i) (D.level i).term.ord_le).unionSites g.second)).IsLogMove
    Λ₂.cutoff Λ₂.argument Λ₂.move
  log₁ : (old.thirdSetting 𝔟 D.large
    ((C.pi (T.n i) (D.level i).term.ord_le).unionSites g.first)).IsLogMove
    Λ₁.cutoff Λ₁.argument Λ₁.move
  source : ∀ y ∈ (C.pi (T.n i) (D.level i).term.ord_le).unionSites g.third,
    old.chainSource D.large 𝔫 ν g.first g.second g.third Z Λ₁.cutoff Λ₂.cutoff Λ₃.cutoff
      Λ₁.argument Λ₂.argument Λ₃.argument y ≤ ϑ₆
  small : 5 * thirdLinkConst C.L ν.rate Cfl Cl (Cβ ν.βd) * ϑ₆ ≤ 1
  envelope : Site C.size → ℝ
  excess : ∀ y, O.excess y = min (O.nearSource y) (envelope y)
  dominates : ∀ y ∈ (D.level i).X \ (D.level i).inside,
    old.chainExcessAt D.large 𝔫 ν g.first g.second g.third Z Λ₁ Λ₂ Λ₃ stage params y ≤ O.excess y

/-- The multiplier for the link factors of `eq:through-product`. -/
def factorConst (L : ℕ) (ν : FlowNumbers) (Cfl K : ℝ) : ℝ :=
  (L : ℝ) ^ 2 * (Cfl * refinedLinkConst L ν.rate K)

omit [NeZero N] [CompactSpace G.carrier] [NormedAddCommGroup E] [NormedSpace ℂ E] in
private theorem third_eq {n : ℕ} {ℓ : Label C n} {P Q : OperationParams}
    {X : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {hL : 28 ≤ C.L}
    {h : ℓ.AreSmallOld P X} {h' : ℓ.AreSmallOld Q X} {Y : Finset (Site C.size)}
    (he : P = Q) : h.thirdSetting 𝔟 hL Y = h'.thirdSetting 𝔟 hL Y := by
  subst Q
  rfl

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
/-- The individual bound with the common excess of the operation, on the
whole finer ball and at its centre, Core `eq:nested-links`. -/
theorem LinkAt.factor {Y : Form1 N C.size} (H : LinkAt (g i) ν K Cfl (O i) Y)
    (h : D.Test r x a b) (hi : i < r) (ho : T.n r ≤ T.n i) (hn : ¬ D.ResetsAt i x) :
    IsLinkFactorAt C.toScales (O i).U.toConfig Y a b ((1 + ν.βd) / 2) x
      (factorConst C.L ν Cfl K * (a / C.spacing ((D.level i).o x) * (O i).excess x)) := by
  have h₆ : 6 ≤ C.L ^ (𝔟).eMc := (show 6 ≤ C.L by have := D.large; omega).trans
    (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _)
  obtain ⟨ha, ha', hb, hba, -⟩ := h.bounds
  obtain ⟨hd, hy⟩ := h.source hi ho hn h₆
  rw [← third_eq (h := H.old) H.operation, ← (g i).first_eq] at hd hy
  have hf := H.based.linkFactor_refined H.rows H.one H.coeff H.nonneg H.exponent.1 H.exponent.2
    H.log₂ H.log₁ H.source H.small ((C.spacing_pos 0).trans_le ha)
    (ha'.trans (D.spacingAt_le hi h.mem)) hb hd hba hy
  rw [H.base, H.field] at hf
  have hK : 0 ≤ K := zero_le_one.trans H.one
  have hfl := H.based.flowConst_nonneg
  have hc : 0 ≤ factorConst C.L ν Cfl K := by unfold factorConst refinedLinkConst; positivity
  refine hf.mono hb.le (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (H.dominates x (mem_sdiff.2 ⟨D.Y_subset_X hi h.mem, ?_⟩))
    (div_nonneg ((C.spacing_pos 0).le.trans ha) (C.spacing_pos _).le)) hc)
  exact fun hx ↦ notMem_cut hi h.mem hn (subset_siteNbhd _ _ hx)

/-- The incoming small logarithm in Core `eq:through-product`. On each bond
of the third setting the product has the declared exponential and lies inside
the logarithm radius. The incoming base is tested on the enlarged setting. -/
theorem LinkAt.incoming {Y : Form1 N C.size} (H : LinkAt (g i) ν K Cfl (O i) Y)
    {KΛ t τ : ℝ} (base : D.BaseAt i (g i) ν A Aℝ (O i).U (O i).F KΛ t τ)
    (hp : p ∈ A) (ht : τ ≤ 1 / 256) (hy : Cfl * (K * H.ϑ₆) ≤ 1 / 256)
    (hf : (O i).frame p = movedForm (C.spacing 0) Y ((O i).F p))
    (c : Fin 4 × Site C.size) (hc : c ∈ bondsIn ((D.level i).Y₁ \ (D.level i).inside)) :
    C.spacing 0 * ‖(O i).frame p c.1 c.2‖ < Real.log 2 ∧
      expMul (C.spacing 0 : ℂ) ((O i).frame p) (O i).U.toConfig c.1 c.2 =
        expMul (C.spacing 0 : ℂ) Y
          (expMul (C.spacing 0 : ℂ) ((O i).F p) (O i).U.toConfig) c.1 c.2 := by
  have hx : c.2 ∈ ((D.level i).smallOld.thirdSetting 𝔟 D.large
      ((C.pi _ (D.level i).term.ord_le).unionSites (g i).first)).Y := by
    rw [(g i).first_eq]
    exact (mem_bondsIn.1 hc).1
  have h₀ := (C.spacing_pos 0).le
  have hb := base.third.unitNorm_le p hp c.2 (LocalisedSetting.Y_subset_X _ hx)
  have hF := (mul_norm_le_unitNorm h₀ c.1).trans ((unitNorm_mono_unit h₀
    (C.spacing_monotone (Nat.zero_le _))).trans hb)
  rw [← third_eq (h := H.old) H.operation] at hx
  have h := H.based
  have hs := (Label.AreSmallOld.chain_flowSources_refined h H.rows H.one H.coeff H.nonneg
    H.exponent.1 H.exponent.2 H.log₂ H.log₁ H.source H.small).1
  have hz := h.flow₁.unitNorm_le_linkSource (β := ν.βd) h.rate_nonneg h.flowConst_nonneg hx
  have hm := H.source c.2 (h.subset₁₂.trans h.subset₂₃ (mem_sdiff.1 hx).1)
  have hY : C.spacing 0 * ‖Y c.1 c.2‖ ≤ Cfl * (K * H.ϑ₆) := by
    conv_lhs => rw [← H.field]
    exact (mul_norm_le_unitNorm h₀ c.1).trans ((unitNorm_mono_unit h₀
      (C.spacing_monotone (Nat.zero_le _))).trans (hz.trans (mul_le_mul_of_nonneg_left
        ((hs _).trans (mul_le_mul_of_nonneg_left hm (zero_le_one.trans H.one)))
          h.flowConst_nonneg)))
  rw [hf]
  refine ⟨(mul_norm_movedForm_le le_rfl hY hF hy ht).trans_lt
    (by linarith [Real.log_two_gt_d9]), ?_⟩
  rw [expMul, expMul, expMul, expU_movedForm (by linarith) (by linarith), mul_assoc]

/-- The two alternatives at one earlier level in `eq:through-product`. -/
structure Passage (g : (D.level i).Grids) (ν : FlowNumbers) (A Aℝ : Set E)
    (O : ∀ j, D.Operation E j) (j : Fin (R + 1)) (B δ : ℝ) : Prop where
  first : ¬ T.second i → (O j).U = (O i).U ∧ (O j).F = (O i).frame
  second : T.second i → ∃ Z : ThirdPassage g ν A Aℝ O j, Z.e ≤ δ ∧ Z.e ≤ B * T.e i

/-- Numbers of Core `eq:through-field` and the comparison of the evaluation radii. -/
structure ProductNumbers (D : T.Geometry 𝔫.toBoundaryParams R) (ν : FlowNumbers)
    (ρ : EvaluationRadii) (r : Fin (R + 1)) (v K Cfl B Ktp δ σ : ℝ) : Prop where
  reset : ResetBound N B Ktp δ
  nonneg : 0 ≤ Ktp
  growth : ∀ i j, i < j → j ≤ C.k → ρ.ρ₀ j ≤ 3 / 4 * 2 ^ (j - i) * ρ.ρ₀ i
  mono : ∀ i ≤ T.n r, ρ.ρ₀ i ≤ ρ.ρ₀ (T.n r)
  field : T.fieldBound C.L Ktp (factorConst C.L ν Cfl K) v ρ.ρ₀ r ≤ σ
  small : σ / 2 ≤ linkProductRadius

/-- Frames before the axial change are the products in Core `eq:through-product`.
There is no earlier reset at the final index: the frame is tested only outside
its reset region. -/
theorem Test.product {P : PairSpaceParams N C G} {KΛ : ℝ}
    (h : D.Test r x a b) (hp : p ∈ A) (hs : s.val + 1 = r.val) (hn : ¬ D.ResetsAt s x)
    (ho : StrictAnti fun j : Fin (R + 1) ↦ T.n j)
    (root : D.ThroughLayers (g 0) ν A Aℝ (O 0).U (O 0).F KΛ P ρ (fun j ↦ (O j).background))
    (links : ∀ i < r, Nonempty (LinkAt (g i) ν K Cfl (O i) (J i p)))
    (frames : ∀ i < r, (O i).frame p = movedForm (C.spacing 0) (J i p) ((O i).F p))
    (changes : ∀ i j : Fin (R + 1), i.val + 1 = j.val → i < s → Passage (g i) ν A Aℝ O j B δ)
    (num : ProductNumbers D ν ρ r v K Cfl B Ktp δ σ) :
    Nonempty (ProductAt O ρ v r (O s).U.toConfig ((O s).frame p) a b ((1 + ν.βd) / 2) x σ) := by
  have hs' : s < r := by omega
  obtain ⟨L⟩ := links s hs'
  have hβ : (1 + ν.βd) / 2 ≤ 1 := by linarith [L.exponent.2]
  have hc : 0 ≤ factorConst C.L ν Cfl K := by
    have := L.based.flowConst_nonneg
    have := zero_le_one.trans L.one
    unfold factorConst refinedLinkConst
    positivity
  obtain ⟨ha, ha', hb, hba, -⟩ := h.bounds
  let V (k : ℕ) := if h : k < r.val then (O ⟨k, by omega⟩).U.toConfig else (O s).U.toConfig
  let F (k : ℕ) := if h : k < r.val then (O ⟨k, by omega⟩).F p else (O s).frame p
  let Y (k : ℕ) := if h : k < r.val then J ⟨k, by omega⟩ p else 0
  have hV (i : Fin (R + 1)) (hi : i < r) : V i = (O i).U.toConfig := dite_eq_left hi
  have hF (i : Fin (R + 1)) (hi : i < r) : F i = (O i).F p := dite_eq_left hi
  have hY (i : Fin (R + 1)) (hi : i < r) : Y i = J i p := dite_eq_left hi
  have hVr : V r = (O s).U.toConfig := dite_eq_right (lt_irrefl _)
  have hFr : F r = (O s).frame p := dite_eq_right (lt_irrefl _)
  rw [← hVr, ← hFr]
  refine nonempty_productAt (J := Y) h.mem ha ha' hb hba hβ (hVr ▸ (O s).U.isGField_toConfig)
    num.growth (num.mono _ ((D.level r).m_le D.large x)) num.nonneg hc ?_ ?_ ?_ ?_ ?_
    num.field num.small
  · have h₀ : (0 : Fin (R + 1)) < r := lt_of_le_of_lt (Fin.zero_le _) hs'
    change IsLinkFactorAt _ (V (0 : Fin (R + 1)).val) (F (0 : Fin (R + 1)).val) _ _ _ _ _
    rw [hV 0 h₀, hF 0 h₀]
    exact h.root (g := g) (O := O) hp root
  · intro i hi hr
    have his : i < s := by
      rcases (show i ≤ s by omega).lt_or_eq with h | rfl
      · exact h
      · exact (hn hr).elim
    let j : Fin (R + 1) := ⟨i.val + 1, by omega⟩
    have hj : j < r := by change i.val + 1 < r.val; omega
    obtain ⟨Z, he, he'⟩ := (changes i j rfl his).second hr.1
    change IsLinkFactorAt _ (V j) (F j) _ _ _ _ _
    rw [hV j hj, hF j hj]
    exact num.reset Z he he' his hs' hr h hp
  · intro i hi _
    obtain ⟨H⟩ := links i hi
    exact (H.excess x).trans_le (min_le_left ..)
  · intro i hi hnr
    rw [hV i hi, hY i hi]
    obtain ⟨H⟩ := links i hi
    exact H.factor (O := O) (g := g) h hi (ho hi).le hnr
  · intro i hi hnr
    rw [hV i hi, hF i hi, hY i hi]
    rcases (show i ≤ s by omega).lt_or_eq with his | rfl
    · let j : Fin (R + 1) := ⟨i.val + 1, by omega⟩
      have hj : j < r := by change i.val + 1 < r.val; omega
      change LocalLinkStep _ _ _ _ _ (V j) _ _ (F j)
      rw [hV j hj, hF j hj]
      have c := changes i j rfl his
      by_cases ht : T.second i
      · obtain ⟨Z, -, -⟩ := c.second ht
        exact Z.step his hs' ht hnr h hp (frames i hi)
      · rw [(c.first ht).1, (c.first ht).2, frames i hi]
        exact localLinkStep_restrict (X := univ) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
          (fun _ _ _ _ ↦ mem_univ _)
    · rw [hs, hVr, hFr, frames _ hi]
      exact localLinkStep_restrict (X := univ) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun _ _ _ _ ↦ mem_univ _)

omit [CompactSpace G.carrier] in
/-- Choose the constant in Core `eq:through-field` from the two coefficients
and the comparison of radii. This separates the smallness test from the sum
over a formation. -/
theorem productNumbers_of_scale {β u m : ℝ} (hR : ResetBound N B Ktp δ) (hk : 0 ≤ Ktp)
    (hρ : ρ.IsValidForBaseCurrent β C.L C.k) (hm : MonotoneOn ρ.ρ₀ (Set.Iic C.k))
    (hv : 0 ≤ v) (hc : 0 ≤ factorConst C.L ν Cfl K)
    (hu : ρ.ρ₀ (T.n r) ≤ u) (ht : 0 ≤ T.τ₀ r)
    (h₁ : 2 * (C.L : ℝ) ^ 2 * max 1 Ktp ≤ m)
    (h₂ : 6 * factorConst C.L ν Cfl K ≤ m)
    (hf : m * (max (T.τ₀ r) (T.maxBelow r (fun i ↦ T.e i * T.w i r)) + v * u) ≤ σ)
    (hs : σ / 2 ≤ linkProductRadius) : ProductNumbers D ν ρ r v K Cfl B Ktp δ σ := by
  have hn := (D.level r).term.ord_le
  refine ⟨hR, hk, fun i j hij hj ↦ hρ.growth₀ i j hij (by exact_mod_cast hj),
    fun _ hi ↦ hm (hi.trans hn) hn hi, le_trans ?_ hf, hs⟩
  let w := T.maxBelow r (fun i ↦ T.e i * T.w i r)
  have hw : 0 ≤ max (T.τ₀ r) w := ht.trans (le_max_left ..)
  have h : max (T.τ₀ r) (Ktp * w) ≤ max 1 Ktp * max (T.τ₀ r) w := by
    apply max_le
    · exact (le_max_left ..).trans (le_mul_of_one_le_left hw (le_max_left ..))
    · exact mul_le_mul_of_nonneg_left (le_max_right ..) hk |>.trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) hw)
  rw [fieldBound, mul_add m]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h₁ hw)
  · rw [mul_assoc]
    have hu₀ := (ρ.ρ₀_pos (T.n r)).le
    exact mul_le_mul h₂ (mul_le_mul_of_nonneg_left hu hv) (mul_nonneg hv hu₀)
      ((by positivity : 0 ≤ 6 * factorConst C.L ν Cfl K).trans h₂)

end ThroughFormation.Geometry

end CoreLean.WilsonLoop
