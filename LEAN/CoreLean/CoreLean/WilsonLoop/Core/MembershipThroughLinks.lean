module

public import CoreLean.LinkProduct
public import CoreLean.WilsonLoop.Core.CollarFlow
public import CoreLean.WilsonLoop.Core.MembershipThroughSum
public import CoreLean.WilsonLoop.Core.TwoMovesCurl
public import CoreLean.WilsonLoop.Core.TwoUnitBound

/-!
# Fields of the links in the finer units

## Main statements

* `LocalisedSetting.IsCollarFlow.nested_links` gives both bounds of Core `eq:nested-links`.
* `IsTwoUnitBoundAt.linkFactor` converts them to the finer units of `eq:link-product`.
* `IsLinkFactorAt.product` applies the arithmetic of `LinkProduct.several_factors` to the
  two-factor estimate of Core `lem:link-product`, isolated as `HasTwoFactorBoundAt`.
* `ThroughFormation.through_field` combines the contribution of the root or reset and
  the sum of the later links, retaining the Hölder bound.

## Implementation notes

The gradient at a neighbouring site reads one more bond. We work with ambient forms
and state the bounds precisely on the ball of the spacing. For the first condition alone
one can take a spacing below the lattice spacing, so this ball is a singleton.

## References

Core `prop:membership-through`, `eq:nested-links`, `eq:nested-units`, `eq:through-field`,
`lem:link-product`, `eq:base`, `prop:third-pair-base`(b).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticeKappa

variable {N : ℕ} {S : Scales} {G : GaugeGroup N}
  {U : Config N S.size} {c : Form1 N S.size} {a b β m : ℝ} {x : Site S.size}

/-- **Core `eq:nested-links`** at a site of the flow domain (for the third link,
`Y₁ ∖ 𝒲₂`). The source estimate is the last bound of `prop:chain-excess` at that site.
Every endpoint within the spacing belongs to the ambient domain. -/
theorem LocalisedSetting.IsCollarFlow.nested_links [NeZero N] [CompactSpace G.carrier]
    {e e' R R' : ℕ} [NeZero R'] {he : e ≤ S.mT} {he' : e' ≤ S.mT}
    {𝔖 : LocalisedSetting he R he' R'} {hG : G.LieInput} {ν : FlowNumbers}
    {Cfl cg C₂₉ t τ : ℝ} {Cβ : ℝ → ℝ} {V : SupportField G 𝔖.X}
    {Z : MinimiserCentre G S} {I : FlowArgument N S}
    {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : 𝔖.IsCollarFlow hG ν Cfl cg Cβ V Z t τ I c g) (hx : x ∈ 𝔖.Y)
    (hf : 0 ≤ Cfl)
    (hs : 𝔖.weightedUnitNorm ν.rate (V.extend 1).toConfig I.move x +
      𝔖.dataNorm ν.rate I.exponent x ≤ C₂₉ * m) :
    IsTwoUnitBoundAt S (V.extend 1).toConfig c (𝔖.D.spacingAt x) (𝔖.D'.spacingAt x)
      ((1 + ν.βd) / 2) x (Cfl * C₂₉ * m) := by
  rw [mul_assoc]
  have H := (h.isFormBoundAt x hx).mono (mul_le_mul_of_nonneg_left hs hf)
  refine ⟨H.1, fun z γ hγ hz ↦ ?_⟩
  have hd := (div_le_one (𝔖.D'.spacingAt_pos x)).2 hz
  rw [spacing_mul_div_spacingAt] at hd ⊢
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have hd' : d1 x z ≤ S.L ^ 𝔖.D'.toDomSeq.sc x := by
    exact_mod_cast (div_le_one (by positivity)).1 hd
  exact H.2 z (𝔖.mem_X_of_d1_le hx (hd'.trans (Nat.pow_le_pow_right S.L_pos (𝔖.sc_le x))))
    γ hγ hd'

/-- The two bounds of Core `eq:link-product`, including the first condition throughout
the ball and the third at its centre. -/
structure IsLinkFactorAt (S : Scales) (U : Config N S.size) (c : Form1 N S.size)
    (a b β : ℝ) (x : Site S.size) (m : ℝ) : Prop extends IsTwoUnitBoundAt S U c a b β x m where
  near : ∀ z, S.spacing 0 * d1 x z ≤ b → unitNorm U c a z ≤ m

/-- **The contribution of one link** in Core `eq:nested-units`. The nearby first
bounds are in the original unit at `x`, as obtained by comparing the neighbouring
units and applying `eq:nested-excess-shift`. -/
theorem IsTwoUnitBoundAt.linkFactor {A B M : ℝ} (h : IsTwoUnitBoundAt S U c A B β x m)
    (ha : 0 < a) (ha' : a ≤ A) (hb : 0 < b) (hb' : b ≤ B) (hβ : 0 ≤ β) (hm : m ≤ M)
    (hz : ∀ z, S.spacing 0 * d1 x z ≤ b → unitNorm U c A z ≤ M) :
    IsLinkFactorAt S U c a b β x (a / A * M) := by
  have hA := ha.trans_le ha'
  have hB := hb.trans_le hb'
  have h₀ := S.spacing_pos 0
  have hM := (unitNorm_nonneg hA.le).trans (h.unitNorm_le.trans hm)
  have hn (z) (hd : S.spacing 0 * d1 x z ≤ b) : unitNorm U c a z ≤ a / A * M :=
    (unitNorm_le_div_mul ha.le hA ha').trans (mul_le_mul_of_nonneg_left (hz z hd) (by positivity))
  refine ⟨⟨hn x (by simpa [d1_self] using hb.le), fun z γ hγ hd ↦ ?_⟩, hn⟩
  have hq : a * b ≤ a / A * (A * B) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hA.ne']
    exact mul_le_mul_of_nonneg_left hb' ha.le
  calc
    _ ≤ a / A * (A * B) * gradIncrement U c x z γ :=
      mul_le_mul_of_nonneg_right hq gradIncrement_nonneg
    _ ≤ a / A * (M * (S.spacing 0 * d1 x z / b) ^ β) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (((h.mono hB.le hm).gradIncrement_le z γ hγ
        (hd.trans hb')).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_left (by positivity) hb hb') hβ) hM)) (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

/-- **Nearby sites in the finer unit** (Core `eq:nested-links` to `eq:link-product`).
With `M = C_e C_fl C₂₉ 𝔢(x)` the bound on the ball follows from the first line of
`eq:nested-links` and `eq:nested-excess-shift`. For the root use `M = τ⁽⁰⁾`.
The ball here need only have the finer radius `b`. -/
theorem IsTwoUnitBoundAt.linkFactor_of_near {e R : ℕ} {he : e ≤ S.mT}
    (D : DomainSeq S e he R) (hR : S.L ≤ R * S.L ^ e) {B M : ℝ}
    (h : IsTwoUnitBoundAt S U c (D.spacingAt x) B β x m)
    (ha : 0 < a) (ha' : a ≤ D.spacingAt x) (hb : 0 < b) (hb' : b ≤ B) (hba : b ≤ a)
    (hβ : 0 ≤ β) (hm : m ≤ M)
    (hz : ∀ z, S.spacing 0 * d1 x z ≤ b → unitNorm U c (D.spacingAt z) z ≤ M) :
    IsLinkFactorAt S U c a b β x (a / D.spacingAt x * ((S.L : ℝ) ^ 2 * M)) := by
  have hM := (unitNorm_nonneg (D.spacingAt_pos x).le).trans (h.unitNorm_le.trans hm)
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  refine h.linkFactor ha ha' hb hb' hβ
    (hm.trans (le_mul_of_one_le_left hM (one_le_pow₀ hL))) fun z hd ↦ ?_
  have hd' := (div_le_one (D.spacingAt_pos x)).2 (hd.trans (hba.trans ha'))
  rw [spacing_mul_div_spacingAt] at hd'
  have h₁ : d1 x z ≤ S.L ^ D.toDomSeq.sc x := by
    have : (0 : ℝ) < S.L := one_pos.trans_le hL
    exact_mod_cast (div_le_one (by positivity)).1 hd'
  have h₂ := D.spacingAt_le_mul_spacingAt hR
    (((dinf_comm z x).trans_le (dinf_le_d1 x z)).trans h₁)
  exact (unitNorm_le_sq_mul (D.spacingAt_pos x).le (D.spacingAt_pos z).le hL h₂).trans
    (mul_le_mul_of_nonneg_left (hz z hd) (sq_nonneg _))

/-- Transport a factor into the common gauge of Core `eq:through-product`. -/
theorem IsLinkFactorAt.gauge (h : IsLinkFactorAt S U c a b β x m)
    {v : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hv : ∀ z, v z ∈ G.carrier) :
    IsLinkFactorAt S (U.gauge v) (AdF1 v c) a b β x m :=
  ⟨(IsTwoUnitBoundAt.gauge_iff hv).2 h.toIsTwoUnitBoundAt, fun z hz ↦
    (unitNorm_gauge a (G.unitary _ (hv z))).trans_le (h.near z hz)⟩

/-- **The two-factor estimate** in the proof of Core `lem:link-product`. This is the
analytic input to the iteration. The logarithm is the principal one in `movedForm`. -/
def HasTwoFactorBoundAt (S : Scales) (U : Config N S.size) (a b β : ℝ) (x : Site S.size)
    (C : ℝ) : Prop :=
  ∀ (A B : Form1 N S.size) (p q : ℝ), p + q ≤ 1 / 128 →
    IsLinkFactorAt S U A a b β x p → IsLinkFactorAt S U B a b β x q →
    IsLinkFactorAt S U (movedForm (S.spacing 0) B A) a b β x (p * (1 + C * q) + q)

/-- **The several-factor step** of Core `lem:link-product`. The sequence of partial
products begins at the root field or the field of the last reset. The two-factor
estimate need only hold at this site and in this setting. -/
theorem IsLinkFactorAt.product {C : ℝ} (hC : 0 ≤ C) (hp : HasTwoFactorBoundAt S U a b β x C)
    {κ : ℕ → ℝ} (hκ : ∀ i, 0 ≤ κ i) {n : ℕ}
    (hs : ∑ i ∈ range (n + 1), κ i ≤ 1 / 256)
    (hl : C * ∑ i ∈ range (n + 1), κ i ≤ Real.log 2)
    {F Y : ℕ → Form1 N S.size} (h₀ : IsLinkFactorAt S U (F 0) a b β x (κ 0))
    (hy : ∀ i < n, IsLinkFactorAt S U (Y i) a b β x (κ (i + 1)))
    (hF : ∀ i < n, F (i + 1) = movedForm (S.spacing 0) (Y i) (F i)) :
    ∃ k ≤ 2 * ∑ i ∈ range (n + 1), κ i, IsLinkFactorAt S U (F n) a b β x k := by
  let K : ℕ → ℝ := Nat.rec (motive := fun _ ↦ ℝ) (κ 0)
    (fun i k ↦ k * (1 + C * κ (i + 1)) + κ (i + 1))
  have hstep (i : ℕ) : K (i + 1) = K i * (1 + C * κ (i + 1)) + κ (i + 1) := rfl
  have hle (i : ℕ) (hi : i ≤ n) : K i ≤ 2 * ∑ j ∈ range (i + 1), κ j := by
    have hsub := sum_le_sum_of_subset_of_nonneg
      (range_subset_range.2 (by omega : i + 1 ≤ n + 1)) (fun j _ _ ↦ hκ j)
    exact LinkProduct.several_factors κ K hκ hC i (hsub.trans hs)
      ((mul_le_mul_of_nonneg_left hsub hC).trans hl) rfl (by
        rintro (_ | j) hj _ _
        · omega
        exact (hstep j).le) i le_rfl
  have hprefix (i : ℕ) (hi : i ≤ n) : IsLinkFactorAt S U (F i) a b β x (K i) := by
    induction i with
    | zero => exact h₀
    | succ i ih =>
      have ht : ∑ j ∈ range (i + 1), κ j + κ (i + 1) ≤ 1 / 256 := by
        rw [← sum_range_succ]
        exact (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
          (fun j _ _ ↦ hκ j)).trans hs
      have hprev := hle i (by omega)
      rw [hF i hi, hstep]
      exact hp _ _ _ _ (by linarith [hκ (i + 1)]) (ih (by omega)) (hy i hi)
  exact ⟨K n, hle n le_rfl, hprefix n le_rfl⟩

namespace ThroughFormation

/-- The field constant `τ^♭` of Core `eq:through-field`, with the maximum over the
earlier levels of the second kind and the radius at the target order. -/
def fieldBound (T : ThroughFormation) (L : ℕ) (Ktp Cκ ν : ℝ) (ρ : ℕ → ℝ) (r : ℕ) : ℝ :=
  2 * L ^ 2 * max (T.τ₀ r) (Ktp * T.maxBelow r (fun s ↦ T.e s * T.w s r)) +
    6 * Cκ * ν * ρ (T.n r)

variable {C : CubeSystem} {𝔟 : BoundaryParams C G} {T : ThroughFormation}
  {R : ℕ} {D : T.Geometry 𝔟 R} {r : Fin (R + 1)}
  {Ktp Cκ ν : ℝ} {ρ : EvaluationRadii}

/-- The contribution of the root or the last reset and the remaining link constants.
The indexing map `f` may enumerate any subset of earlier levels, without repetitions. -/
theorem Geometry.sum_le_fieldBound [NeZero N] (D : T.Geometry 𝔟 R)
    {P : PairSpaceParams N C G} {K : ℝ} {E : Fin (R + 1) → ℝ}
    {p : ∀ s, PairOn N (D.level s).Y₁} {V : Fin (R + 1) → GField G C.size}
    {source nearSource excess : Fin (R + 1) → Site C.size → ℝ}
    (hn : StrictAnti fun s : Fin (R + 1) ↦ T.n s)
    {y : Site C.size} (hx : y ∈ (D.level r).Y)
    (ha : 0 ≤ a) (ha' : a ≤ C.spacing ((D.level r).m D.large y))
    (hν : 0 ≤ ν) (hK : 0 ≤ Ktp) (hC : 0 ≤ Cκ)
    (hρ : ∀ i j, i < j → j ≤ C.k → ρ.ρ₀ j ≤ 3 / 4 * 2 ^ (j - i) * ρ.ρ₀ i)
    (hmono : ρ.ρ₀ ((D.level r).m D.large y) ≤ ρ.ρ₀ (T.n r))
    {n : ℕ} (f : Fin n → Fin (R + 1)) (hf : Function.Injective f) (hr : ∀ i, f i < r)
    (hout : ∀ i, y ∉ (D.level (f i)).term.chainNbhd (T.P (f i)) (D.level (f i)).components 2)
    (hmoves : ∀ i, D.MembershipMoves (f i) P ρ ν K (E (f i)) (p (f i)) (V (f i))
      (source (f i)) (nearSource (f i)) (excess (f i)))
    (he : ∀ i, excess (f i) y ≤ nearSource (f i) y) {κ : ℕ → ℝ}
    (h₀ : κ 0 ≤ (C.L : ℝ) ^ 2 * T.τ₀ r ∨ ∃ s < r.val, T.second s ∧
      κ 0 ≤ (C.L : ℝ) ^ 2 * (Ktp * (T.e s * T.w s r)))
    (hκ : ∀ i : Fin n, κ (i.val + 1) ≤
      Cκ * (a / C.spacing ((D.level (f i)).o y) * excess (f i) y)) :
    2 * ∑ j ∈ range (n + 1), κ j ≤ T.fieldBound C.L Ktp Cκ ν ρ.ρ₀ r := by
  have hsum := D.nested_sum (excess := excess) (nearSource := nearSource) (source := source)
    (E := E) (K := K) (p := p) (U := V) (P := P) hn hx ha ha' hν hρ hmono (univ.image f)
    (by simpa using hr) (by simpa using hout) (by simpa using hmoves) (by simpa using he)
  rw [sum_image hf.injOn] at hsum
  have hs := sum_le_sum (s := univ) (fun i _ ↦ hκ i)
  rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun i ↦ κ (i + 1))] at hs
  have hb : κ 0 ≤ (C.L : ℝ) ^ 2 *
      max (T.τ₀ r) (Ktp * T.maxBelow r (fun s ↦ T.e s * T.w s r)) := by
    rcases h₀ with h | ⟨s, hs, hsecond, h⟩
    · exact h.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _))
    exact h.trans (mul_le_mul_of_nonneg_left (le_max_of_le_right
      (mul_le_mul_of_nonneg_left (le_maxBelow (u := fun t ↦ T.e t * T.w t r) hs hsecond)
        hK)) (sq_nonneg _))
  rw [sum_range_succ', fieldBound]
  linarith only [hb, hs.trans (mul_le_mul_of_nonneg_left hsum hC)]

/-- **The first and third conditions of `eq:base` for the frame field** at a site
where Core `eq:through-product` represents it, with the bound of `eq:through-field`.
Use `Geometry.sum_le_fieldBound` for the total. This is the local argument of
`prop:third-pair-base`(b), conditional on the two-factor estimate. The frame need
agree with the product only at the sites and neighbours read by the two conditions. -/
theorem through_field {Cprod : ℝ} (hC : 0 ≤ Cprod) (hb : 0 ≤ b)
    (hp : HasTwoFactorBoundAt S U a b β x Cprod) {κ : ℕ → ℝ} (hκ : ∀ i, 0 ≤ κ i)
    {n : ℕ} {F Y : ℕ → Form1 N S.size}
    (h₀ : IsLinkFactorAt S U (F 0) a b β x (κ 0))
    (hy : ∀ i < n, IsLinkFactorAt S U (Y i) a b β x (κ (i + 1)))
    (hF : ∀ i < n, F (i + 1) = movedForm (S.spacing 0) (Y i) (F i))
    (hframe : ∀ p, S.spacing 0 * d1 x p ≤ b → ∀ μ,
      F n μ p = c μ p ∧ ∀ j, F n μ (p + unit _ j) = c μ (p + unit _ j))
    {j : ℕ} (hs : 2 * ∑ i ∈ range (n + 1), κ i ≤ T.fieldBound S.L Ktp Cκ ν ρ.ρ₀ j)
    (ht : T.fieldBound S.L Ktp Cκ ν ρ.ρ₀ j ≤ 1 / 128)
    (hl : Cprod * T.fieldBound S.L Ktp Cκ ν ρ.ρ₀ j ≤ 2 * Real.log 2) :
    IsTwoUnitBoundAt S U c a b β x (T.fieldBound S.L Ktp Cκ ν ρ.ρ₀ j) := by
  obtain ⟨k, hk, H⟩ := h₀.product hC hp hκ (n := n) (by linarith only [hs, ht])
    (by linarith only [hl, mul_le_mul_of_nonneg_left hs hC]) hy hF
  exact (H.toIsTwoUnitBoundAt.mono hb (hk.trans hs)).congr hb
    fun p h μ ↦ ⟨rfl, hframe p h μ⟩

end ThroughFormation

end CoreLean.WilsonLoop
