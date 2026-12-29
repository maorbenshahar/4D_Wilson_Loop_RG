module

public import CoreLean.WilsonLoop.Core.PlaquetteComparison
public import CoreLean.WilsonLoop.Core.ReferenceBaseForm
public import CoreLean.WilsonLoop.Core.UnitBound
public import CoreLean.WilsonLoop.Core.UnitGaugeHolder

/-!
# Two minimisers in the axial gauge with close averages, and the modulus of their form

The three identities of `prop:third-inside` compare two minimal configurations `U₁`, `U₂` on a
support `W` of a sequence of domains, both in the axial gauge, whose averages differ by `e^{iB}`.
The comparison gives `U₂ = (e^{ia₀𝓗}U₁)^w` on `W`, and `𝓗` and `w - 1` are small at the sites which
are far from the bonds on which `B` is large.  This file has the argument in general, and the
Hölder modulus of the first differences of `𝓗` ("The transformations and the modulus" in the proof
of the proposition).

## Main statements

* `CoreLean.WilsonLoop.IsComparisonMove.restrict_eq_of_mem_orbit`: a field in the axial gauge which
  is in the orbit of the moved field is the moved field.
* `CoreLean.WilsonLoop.ComparisonConstants.ComparesAt.exists_isComparisonMove_and_restrict_eq`: the
  comparison of two minimisers in the axial gauge, as an equality on the support.
* `CoreLean.WilsonLoop.isUnitBoundAt_of_hasFormBounds`: the bounds of a form near a site, with the
  Hölder modulus of its first differences, from the four bounds of the form.
* `CoreLean.WilsonLoop.DomainSeq.isUnitBoundAt_of_comparisonFieldSize_le`: the same from bounds of
  the left side of `eq:comparison`, each in the unit of its site.
* `CoreLean.WilsonLoop.IsMoveBoundAt`: the bounds `eq:third-inside-bounds` of a move at a site, with
  the bound of its gauge transformation and the modulus of its form.
* `CoreLean.WilsonLoop.IsComparisonMove.isMoveBoundAt`: a move of a minimiser whose data differ only
  on far bonds has these bounds; the common step of the three identities.
* `CoreLean.WilsonLoop.HasComparisonBounds.isMoveBoundAt`: the same from the first line of
  `eq:comparison`, for several sets of bonds, each with its own bound and distance.

## Implementation notes

* **The modulus.**  The Core differentiates the kernel and sums the third line of
  `eq:background-derivative` over the bonds.  We use the interior Schauder estimate
  (`HasUnitGaugeOn.sq_mul_gradIncrement_le`): the left side of `eq:comparison` in Lean has also the
  Laplacian of the form, and the four bounds on the cube `Q(x)` give the modulus in its centre, for
  every exponent below `1`, if the base has there a gauge in which it is close to `1`.

## References

* Core: `prop:third-inside`, `prop:comparison`(ii), (iii), `lem:axial-representative`,
  `eq:background-derivative`, `eq:unit-norms`, `eq:unit-gauge`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

open Finset _root_.CoreLean.GaugeGroup

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks LatticeKappa LatticePaths WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales}

/-! ### Two minimisers in the axial gauge -/

section Move

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {W : Finset (Site S.size)}

omit [NeZero N] [NeZero R] in
/-- **The axial gauge of the continuation by another field** (Core, `def:axial-gauge` on a support):
a field on `W ⊇ Ω₁` in the axial gauge of a sequence is, continued by any gauge field, in that of
every sequence with smaller domains. -/
theorem DomainSeq.IsAxialGaugeOn.isAxialGauge_extend {e' R' : ℕ} {he' : e' ≤ S.mT}
    {D' : DomainSeq S e' he' R'} {𝔱 : TransportRule G S} {V : Data G S} {U : SupportField G W}
    (h : D.IsAxialGaugeOn W 𝔱 hr V U) (hΩ : ∀ j, D'.Ω j ⊆ D.Ω j) (hW : D.Ω 1 ⊆ W)
    (F : GField G S.size) : D'.IsAxialGauge 𝔱 hr (U.extend F) :=
  ((DomainSeq.isAxialGauge_congr hW fun _ hb ↦ (SupportField.extend_of_mem _ U hb).trans
    (SupportField.extend_of_mem _ U hb).symm).1 h).of_Ω_subset hΩ

omit [NeZero N] in
/-- **The axial gauge fixes the transform of the moved field** (Core, `lem:axial-representative`, as
used in the proof of `prop:third-inside`, "The second identity"): if `V` and `U` are in the axial
gauge of the mean transports and `U` is on the support in the orbit of `(e^{ia₀𝓗}V)^w` under `𝒢_𝐁`,
then `U = (e^{ia₀𝓗}V)^w` on the support. -/
theorem IsComparisonMove.restrict_eq_of_mem_orbit {V U : GField G S.size} {a₀ δ C C' : ℝ}
    {B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG} {H : Form1 N S.size}
    {hH : ∀ μ x, H μ x ∈ G.lie} {w : Site S.size → G.carrier}
    (h : IsComparisonMove hr hG D W V a₀ δ C C' B H hH w) (hW : D.ContainsΩOneBonds W)
    (hV : D.IsAxialGauge (TransportRule.mean S hr hG) hr V)
    (hU : D.IsAxialGauge (TransportRule.mean S hr hG) hr U)
    (horb : SupportField.restrict W U ∈ MulAction.orbit (D.detGauges G)
      (SupportField.restrict W (V.spacingMove hH w))) :
    SupportField.restrict W U = SupportField.restrict W (V.spacingMove hH w) := by
  obtain ⟨u, hu, hUu⟩ := DomainSeq.mem_orbit_detGauges_iff.1 horb
  have key {F : GField G S.size} (hF : D.IsAxialGauge (TransportRule.mean S hr hG) hr F) :
      D.IsAxialGaugeOn W (TransportRule.mean S hr hG) hr (1 : Data G S)
        (SupportField.restrict W F) :=
    (DomainSeq.isAxialGauge_congr hW.Ω_one_subset fun _ hb ↦
      ((SupportField.extend_of_mem _ (SupportField.restrict W _) hb).trans rfl).symm).1 hF
  have hax := key hU
  rw [hUu] at hax ⊢
  exact hW.gauge_eq_self hu (key (hV.isAxialGaugeOf_iff.1 h.isAxialGaugeOf)) hax

/-- **Two minimisers in the axial gauge with the averages `e^{iB}𝖵₁` and `𝖵₁`** (Core,
`prop:comparison`(i)–(iii), as used three times in the proof of `prop:third-inside`): if
`prop:comparison` holds at the numbers `Q`, the block size `M₁ = L^{m₁}` and a width `R₂ ≥ 2L`,
there are numbers `ϱ` and `C ≥ 0` with the following property.  Let `U₁`, `U₂` be the critical
fields of two settings of the proposition with the same second sequence `D'` on the support `W`,
`R'M' ≥ ϱ`, both in the axial gauge of `D'` for the mean transports, and let the averages of `U₂` be
`e^{iB}` times those of `U₁` at the bonds of the layers of `D'` in `W`, with `‖B‖_∞ ≤ ρ`.  Then
`U₂ = (e^{ia₀𝓗}U₁)^w` on `W` for a move of `U₁` for `B` (`IsComparisonMove`), which has also the
first line of `eq:comparison`, the sum over the bonds (`HasComparisonBounds`).

This is `exists_isComparisonMove_and_mem_orbit` with the orbit reduced to one field. -/
theorem ComparisonConstants.ComparesAt.exists_isComparisonMove_and_restrict_eq
    {L m₁ R₂ : ℕ} {Q : ComparisonConstants} (h : Q.ComparesAt hG hr L m₁ R₂) (hR₂ : 2 * L ≤ R₂) :
    ∃ ϱ C : ℝ, 0 ≤ C ∧
      HoldsOnSupportsAt L m₁ R₂ fun {S e' _ R' _} D' W ↦ ϱ ≤ ((R' * S.L ^ e' : ℕ) : ℝ) →
        ∀ ⦃e₁ : ℕ⦄ ⦃he₁ : e₁ ≤ S.mT⦄ ⦃R₁ : ℕ⦄ [NeZero R₁] ⦃D₁ : DomainSeq S e₁ he₁ R₁⦄
          ⦃W₁ : Finset (Site S.size)⦄ ⦃V₁ : Data G S⦄ ⦃U₁ : SupportField G W₁⦄ ⦃ε₁ : ℝ⦄
          ⦃e₂ : ℕ⦄ ⦃he₂ : e₂ ≤ S.mT⦄ ⦃R₂ : ℕ⦄ [NeZero R₂] ⦃D₂ : DomainSeq S e₂ he₂ R₂⦄
          ⦃W₂ : Finset (Site S.size)⦄ ⦃V₂ : Data G S⦄ ⦃U₂ : SupportField G W₂⦄ ⦃ε₂ : ℝ⦄,
          IsComparisonSetting hG hr D₁ W₁ D' W V₁ U₁ Q ε₁ →
          IsComparisonSetting hG hr D₂ W₂ D' W V₂ U₂ Q ε₂ →
          D'.IsAxialGauge (TransportRule.mean S hr hG) hr (U₁.extend 1) →
          D'.IsAxialGauge (TransportRule.mean S hr hG) hr (U₂.extend 1) →
          ∀ ⦃B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG⦄,
          (∀ j b, ‖LieSpace.val (B j b)‖ ≤ Q.ρ) →
          (Data.averages hr (U₂.extend 1)).EqOnLayers D' W
            (Data.expMul hG B (Data.averages hr (U₁.extend 1))) →
          ∃ H hH w, IsComparisonMove hr hG D' W (U₁.extend 1) Q.a₀ Q.δ₂ C Q.Ctm B H hH w ∧
            HasComparisonBounds D' (U₁.extend 1) Q.δ₂ (2 * Q.B₆) Q.Ctm (D'.lieRows hG B) H
              (fun x ↦ (w x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) ∧
            SupportField.restrict W (U₂.extend 1) =
              SupportField.restrict W ((U₁.extend 1).spacingMove hH w) := by
  obtain ⟨ϱ₁, _, _, h₁⟩ := h.exists_isComparisonMove_and_mem_orbit hR₂
  obtain ⟨ϱ₂, C, hC, h₂⟩ := h.exists_isComparisonMove_and_hasComparisonBounds hR₂
  refine ⟨max ϱ₁ ϱ₂, C, hC, fun S e' he' R' _ D' hD' heM₁ W hϱ e₁ he₁ R₁ _ D₁ W₁ V₁ U₁ ε₁ e₂ he₂
    R₂' _ D₂ W₂ V₂ U₂ ε₂ hX₁ hX₂ hU₁ hU₂ B hB hBeq ↦ ?_⟩
  obtain ⟨hϱ₁, hϱ₂⟩ := max_le_iff.1 hϱ
  obtain ⟨_, _, _, hmove', horb⟩ := h₁ D' hD' heM₁ W hϱ₁ hX₁ hX₂ hB hBeq
  obtain ⟨H, hH, w, hmove, hbd⟩ := h₂ D' hD' heM₁ W hϱ₂ hX₁ hB
  have hL := S.L_pos
  exact ⟨H, hH, w, hmove, hbd, hmove.restrict_eq_of_mem_orbit
    (W.containsΩOneBonds (by have := hD'.L_eq; omega)) hU₁ hU₂
    -- both moved fields are critical for the same data
    ((hmove.isCritical_iff _).1 ((hmove'.isCritical_iff _).2 horb))⟩

end Move

/-! ### The modulus of the first differences -/

/-- **The bounds of a form near a site with the Hölder modulus** (Core, the third line of
`eq:background-derivative` and `eq:unit-norms`; the proof of `prop:third-inside`, "The
transformations and the modulus"): if the four bounds of a form `F` over a gauge field `U` hold with
the constant `τ` in the unit `a_j` at the sites within `2a_j` of `x`, and `U` has there a gauge in
which it is close to `1` (`eq:unit-gauge`), then in the ball of radius `a_j` about `x` the norm
`N(F; ·)` is at most `2τ`, and the first differences of `F` are Hölder continuous with every
exponent `0 < β < 1`, with the constant `C_β τ`. -/
theorem isUnitBoundAt_of_hasFormBounds (hmT : 2 ≤ S.mT) {j : ℕ} (hj : j ≤ S.k)
    {U : Config N S.size} (hUG : IsGField G U) {F : Form1 N S.size} {x : Site S.size} {β τ t : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) {Q : Finset (Site S.size)}
    (hQ : ∀ z, dinf z x ≤ 2 * S.L ^ j → z ∈ Q)
    (hU : HasUnitGaugeOn G (S.spacing 0) (S.spacing j) U Q t)
    (ht : t ≤ retainedVectorSchauderGaugeCutoff N)
    (h : ∀ z ∈ Q, HasFormBounds U F (S.spacing j) τ z) :
    IsUnitBoundAt S U F j (S.L ^ j) β x (2 * τ) ((9 * InteriorSchauder.CI β + 4) * τ) where
  unitNorm_le p hp := (h p (hQ p (by
    rw [dinf_comm]
    exact ((dinf_le_d1 x p).trans hp).trans (Nat.le_mul_of_pos_left _ two_pos)))).unitNorm_le
      (S.spacing_pos j)
  gradIncrement_le _ _ hγ hd :=
    hU.sq_mul_gradIncrement_le hmT hj hUG hQ ht hβ₀ hβ₁ (fun μ z hz ↦ (h z hz).norm_le μ)
      (fun i z hz ↦ (h z hz).grad_le i) (fun μ z hz ↦ (h z hz).lap_le μ) hγ hd

/-- **The modulus of the form of `eq:comparison`** (Core, the proof of `prop:third-inside`, "The
transformations and the modulus"): let the left side of `eq:comparison`, each time in the unit of
the site, be at most `τ` at the sites of the cube `Q(x)`, and let the base have there a gauge in
which it is close to `1` (`eq:unit-gauge`).  Then in the ball of radius `a(x)` about `x` the norm
`N(F; ·)` in the unit `a(x)` is at most `2L³τ`, and the first differences of `F` are Hölder
continuous with every exponent `0 < β < 1`, with the constant `C_β L³τ`. -/
theorem DomainSeq.isUnitBoundAt_of_comparisonFieldSize_le {e R : ℕ} {he : e ≤ S.mT}
    {D : DomainSeq S e he R} (hRM : 2 * S.L ≤ R * S.L ^ e) (hmT : 2 ≤ S.mT) {U : GField G S.size}
    {F : Form1 N S.size} {x : Site S.size} {β τ t : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hU : HasUnitGaugeOn G (S.spacing 0) (D.spacingAt x) U.toConfig (D.unitCube x) t)
    (ht : t ≤ retainedVectorSchauderGaugeCutoff N)
    (h : ∀ z ∈ D.unitCube x, comparisonFieldSize U F (D.spacingAt z) z ≤ τ) :
    IsUnitBoundAt S U.toConfig F (D.toDomSeq.sc x) (S.L ^ D.toDomSeq.sc x) β x
      (2 * ((S.L : ℝ) ^ 3 * τ)) ((9 * InteriorSchauder.CI β + 4) * ((S.L : ℝ) ^ 3 * τ)) :=
  isUnitBoundAt_of_hasFormBounds hmT (D.toDomSeq.sc_le x) U.isGField_toConfig hβ₀ hβ₁
    (fun _ hz ↦ D.mem_unitCube.2 hz) hU ht fun z hz ↦ DomainSeq.hasFormBounds_of_mem_unitCube hRM hz
      (hasFormBounds_of_comparisonFieldSize_le (D.spacingAt_pos z).le (h z hz))

/-! ### The bounds of a move at a site -/

/-- **The bounds of a move `(e^{ia₀𝓗}V)^w` at a site `x` in the unit `a_j`** (Core,
`eq:third-inside-bounds` with the two sentences after it), with the number `q`:

* the left side of `eq:third-inside-bounds`, `a_j‖𝓗(x)‖ + a_j²‖(∇_V𝓗)(x)‖ + a_j³‖(D_V^*D_V𝓗)(x)‖`,
  here together with `a_j³‖(Δ_V𝓗)(x)‖`, is at most `q`;
* `w(x)` is within `q` of `1`;
* in the ball of radius `a_j` about `x` one has `N(𝓗; ·) ≤ q`, and the first differences of `𝓗` are
  Hölder continuous at the scale `a_j` with every exponent `0 < β < 1` and the constant `C_β q`. -/
structure IsMoveBoundAt (V : GField G S.size) (H : Form1 N S.size)
    (w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (j : ℕ) (x : Site S.size) (q : ℝ) : Prop where
  size_le : comparisonFieldSize V H (S.spacing j) x ≤ q
  gauge_le : ‖(w x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ q
  isUnitBoundAt : ∀ β : ℝ, 0 < β → β < 1 →
    IsUnitBoundAt S V.toConfig H j (S.L ^ j) β x q ((9 * InteriorSchauder.CI β + 4) * q)

omit [NeZero N] in
/-- The bounds with a larger number. -/
theorem IsMoveBoundAt.mono {V : GField G S.size} {H : Form1 N S.size}
    {w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {j : ℕ} {x : Site S.size} {q q' : ℝ}
    (h : IsMoveBoundAt V H w j x q) (hq : q ≤ q') : IsMoveBoundAt V H w j x q' where
  size_le := h.size_le.trans hq
  gauge_le := h.gauge_le.trans hq
  isUnitBoundAt β hβ₀ hβ₁ := (h.isUnitBoundAt β hβ₀ hβ₁).mono hq <|
    mul_le_mul_of_nonneg_left hq (by have := InteriorSchauder.CI_nonneg hβ₀ hβ₁; positivity)

/-- **The bounds of a move from those of `eq:comparison` on the cube `Q(x)`** (Core, the proof of
`prop:third-inside`, "The transformations and the modulus"), if the base has there a gauge in which
it is close to `1`. -/
theorem DomainSeq.isMoveBoundAt_of_comparisonFieldSize_le {e R : ℕ} {he : e ≤ S.mT}
    {D : DomainSeq S e he R} (hRM : 2 * S.L ≤ R * S.L ^ e) (hmT : 2 ≤ S.mT) {V : GField G S.size}
    {F : Form1 N S.size} {w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {x : Site S.size} {τ t : ℝ}
    (hV : HasUnitGaugeOn G (S.spacing 0) (D.spacingAt x) V.toConfig (D.unitCube x) t)
    (ht : t ≤ retainedVectorSchauderGaugeCutoff N)
    (h : ∀ z ∈ D.unitCube x, comparisonFieldSize V F (D.spacingAt z) z ≤ τ)
    (hw : ‖(w x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 2 * ((S.L : ℝ) ^ 3 * τ)) :
    IsMoveBoundAt V F w (D.toDomSeq.sc x) x (2 * ((S.L : ℝ) ^ 3 * τ)) where
  size_le := by
    have h₁ := h x (D.self_mem_unitCube x)
    have h₀ : 0 ≤ τ := (comparisonFieldSize_nonneg V F (D.spacingAt_pos x).le x).trans h₁
    have hL : (1 : ℝ) ≤ (S.L : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast S.L_pos)
    exact h₁.trans (by nlinarith)
  gauge_le := hw
  isUnitBoundAt _ hβ₀ hβ₁ := (DomainSeq.isUnitBoundAt_of_comparisonFieldSize_le hRM hmT hβ₀ hβ₁ hV
    ht h).mono le_rfl (by
      have h₀ := (comparisonFieldSize_nonneg V F (D.spacingAt_pos x).le x).trans
        (h x (D.self_mem_unitCube x))
      have := InteriorSchauder.CI_nonneg hβ₀ hβ₁
      have h₁ : 0 ≤ (S.L : ℝ) ^ 3 * τ := by positivity
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/-- **The move of a minimiser whose data differ on far bonds only** (Core, `prop:third-inside`, the
common step of the proofs of its three identities): let `(e^{ia₀𝓗}V)^w` be the move of `V` for `B`
(`IsComparisonMove`), and suppose that seen from the block of every site of the cube `Q(x)` one has
`‖B(c')‖ ≤ β₁`, or a weighted distance of at least `d` and `‖B(c')‖ ≤ β₂`, for every bond `c'` of
the layers.  If the base `V` has on `Q(x)` a gauge in which it is close to `1`, the move has at `x`
the bounds of `eq:third-inside-bounds` in the unit of `x` with the number
`2L³ max(1, C') C (β₁ + e^{-δd/2}β₂)`. -/
theorem IsComparisonMove.isMoveBoundAt [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
    {W : Finset (Site S.size)} {V : GField G S.size} {a₀ δ C C' : ℝ}
    {B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG} {H : Form1 N S.size}
    {hH : ∀ μ x, H μ x ∈ G.lie} {w : Site S.size → G.carrier}
    (h : IsComparisonMove hr hG D W V a₀ δ C C' B H hH w) (hC : 0 ≤ C)
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hmT : 2 ≤ S.mT) {x : Site S.size} {t : ℝ}
    (hV : HasUnitGaugeOn G (S.spacing 0) (D.spacingAt x) V.toConfig (D.unitCube x) t)
    (ht : t ≤ retainedVectorSchauderGaugeCutoff N) {β₁ d β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hB : ∀ z ∈ D.unitCube x, D.RowSplitLE B β₁ d β₂ (SmallFieldBlocks.bc D.toDomSeq z)) :
    IsMoveBoundAt V H (fun x ↦ (w x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) (D.toDomSeq.sc x) x
      (2 * ((S.L : ℝ) ^ 3 * (max 1 C' * C * (β₁ + Real.exp (-(δ / 2 * d)) * β₂)))) := by
  have hq : 0 ≤ C * (β₁ + Real.exp (-(δ / 2 * d)) * β₂) := by positivity
  have hL : (1 : ℝ) ≤ (S.L : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast S.L_pos)
  refine DomainSeq.isMoveBoundAt_of_comparisonFieldSize_le hRM hmT hV ht
    (fun z hz ↦ (h.size_le z β₁ d β₂ hβ₁ hβ₂ (hB z hz)).trans ?_)
    ((h.norm_gauge_sub_one_le x β₁ d β₂ hβ₁ hβ₂ (hB x (D.self_mem_unitCube x))).trans ?_)
  · rw [mul_assoc]
    exact le_mul_of_one_le_left hq (le_max_left _ _)
  · have h₁ : C' * (C * (β₁ + Real.exp (-(δ / 2 * d)) * β₂)) ≤
        max 1 C' * C * (β₁ + Real.exp (-(δ / 2 * d)) * β₂) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hq
    have h₂ : 0 ≤ max 1 C' * C * (β₁ + Real.exp (-(δ / 2 * d)) * β₂) := by
      rw [mul_assoc]
      exact mul_nonneg (zero_le_one.trans (le_max_left _ _)) hq
    nlinarith

omit [NeZero N] in
/-- **The rows of a function `B` on the bonds of the layers**: the growth of the rows
(`DomainSeq.RowGrowthLE`) read on the bonds of the layers. -/
theorem DomainSeq.rowGrowthLE_lieRows {hG : G.LieInput} {e R : ℕ} {he : e ≤ S.mT} [NeZero R]
    {D : DomainSeq S e he R} {B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG} {δ β : ℝ}
    {y : Site S.size}
    (h : ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj,
      ‖LieSpace.val (B j b)‖ ≤ β * Real.exp (δ * D.siteDist y ((S.cells j hj).centre b.2))) :
    D.RowGrowthLE (D.lieRows hG B) δ β y := fun c ↦
  h _ _ _ (D.mem_layerBonds_lbondSite c)

/-- **The bounds of a move from the first line of `eq:comparison`** (Core, the proof of
`prop:third-inside`: "the first line of `eq:comparison` is a sum over the bonds, and its second line
bounds the sum over any set of bonds"): if, seen from the block of every site of the cube `Q(x)`,
the rows are at most `β e^{(δ/2) d(y, c'_-)}`, and the base has on `Q(x)` a gauge in which it is
close to `1`, the move has at `x` the bounds of `eq:third-inside-bounds` in the unit of `x` with the
number `2L³ max(1, C') 8 C c₁(½, δ/2) β`.  The number `β` can be read off for several sets of bonds,
each with its own bound and distance.  This holds also for the moves at complex data
(`IsComplexComparisonMove`). -/
theorem HasComparisonBounds.isMoveBoundAt {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
    {D : DomainSeq S e he R} {V : GField G S.size} {δ C C' : ℝ}
    {b : SequenceIndex.LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ} {H : Form1 N S.size}
    {w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} (h : HasComparisonBounds D V δ C C' b H w)
    (hδ : 0 < δ) (hC : 0 ≤ C) (hC' : 0 ≤ C') (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hr1 : summationR1 S.L (1 / 2) (δ / 2) ≤ ((R * S.L ^ e : ℕ) : ℝ)) (hmT : 2 ≤ S.mT)
    {x : Site S.size} {t : ℝ}
    (hV : HasUnitGaugeOn G (S.spacing 0) (D.spacingAt x) V.toConfig (D.unitCube x) t)
    (ht : t ≤ retainedVectorSchauderGaugeCutoff N) {β : ℝ} (hβ : 0 ≤ β)
    (hb : ∀ z ∈ D.unitCube x, D.RowGrowthLE b (δ / 2) β (SmallFieldBlocks.bc D.toDomSeq z)) :
    IsMoveBoundAt V H w (D.toDomSeq.sc x) x (2 * ((S.L : ℝ) ^ 3 *
      (max 1 C' * (8 * C * summationC1 S.L (1 / 2) (δ / 2) * β)))) := by
  have hc := summationC1_nonneg S.L (1 / 2) (δ / 2)
  have hq : 0 ≤ 8 * C * summationC1 S.L (1 / 2) (δ / 2) * β := by positivity
  have hL : (1 : ℝ) ≤ (S.L : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast S.L_pos)
  have hRM' : S.L ≤ R * S.L ^ e := by omega
  refine DomainSeq.isMoveBoundAt_of_comparisonFieldSize_le hRM hmT hV ht
    (fun z hz ↦ (h.size_le_of_rowGrowthLE hδ hC hRM' hr1 hβ (hb z hz)).trans
      (le_mul_of_one_le_left hq (le_max_left _ _)))
    ((h.norm_gauge_sub_one_le_of_rowGrowthLE hδ hC hC' hRM' hr1 hβ
      (hb x (D.self_mem_unitCube x))).trans ?_)
  have h₁ := mul_le_mul_of_nonneg_right (le_max_right 1 C') hq
  have h₂ : 0 ≤ max 1 C' * (8 * C * summationC1 S.L (1 / 2) (δ / 2) * β) :=
    mul_nonneg (zero_le_one.trans (le_max_left _ _)) hq
  nlinarith

end WilsonLoop

end CoreLean
