module

public import CoreLean.WilsonLoop.Core.ConstructionPairs
public import CoreLean.WilsonLoop.Core.DomainSites
public import CoreLean.WilsonLoop.Core.LabelTermSets
public import CoreLean.WilsonLoop.Proof.LowerScaleChain
public import CoreLean.WilsonLoop.Proof.SecondFineMixed

/-!
# The pairs read at the lower scales — Core `prop:lower-scale-chain`

## Main statements

* `TermAction.LowerScalePairs.lowerScaleReading` supplies the hypotheses of the sum estimate.
* `exists_lowerScaleChain_le_of_pairs` bounds the sum for these sets of arguments.

## Implementation notes

At a site where the cutoff is nonzero, (E1) at order j applies in the unit aⱼ.
The adjacent layer costs L² and passing from normalized Hilbert–Schmidt norm to
operator norm costs √N. Farther down in scale we work directly in the unit aᵢ,
using (S1) in a real gauge, then (E3) for the argument P. The second entry of P
does not enter the plaquette estimate.

## References

Core `prop:lower-scale-chain`, `cor:left-behind-pairs`, `def:evaluation-pairs`,
`lem:base-smooth`, `def:smooth-pair`, `cor:moved-plaquette`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open CubeGrid LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {j i n : ℕ} {β t β' r : ℝ}

section Plaquettes

variable {S : Scales} {Y : Finset (Site S.size)} {U : Config N S.size}
  {x : Site S.size} {μ ν : Fin 4}

/-- Local operator norm version of Core `cor:moved-plaquette`. It suffices that U
is real on the bonds of Y. Both (S1) and (E3) give the two bounds on B. -/
private theorem norm_plaq_expMul_sub_one_le {a : ℝ} {B : Form1 N S.size}
    (hU : ∀ b ∈ bondsIn Y, U b.1 b.2 ∈ G.carrier)
    (hB : ∀ b ∈ bondsIn Y, ‖B b.1 b.2‖ ≤ r / S.spacing i)
    (hd : ∀ y σ τ, plaqCorners y σ τ ⊆ Y →
      ‖Dfw (S.spacing 0 : ℂ) U σ (B τ) y‖ ≤ 2 * (r / S.spacing i ^ 2))
    (ha : 0 ≤ a) (hsm : Real.sqrt N * a ≤ 1 / 512) (hr : r ∈ Set.Icc (0 : ℝ) (1 / 512))
    (hx : plaqCorners x μ ν ⊆ Y)
    (hp : ‖(plaq U μ ν x).val - 1‖ ≤ a * (S.spacing 0 / S.spacing i) ^ 2) :
    ‖(plaq (expMul (S.spacing 0) B U) μ ν x).val - 1‖ ≤
      (a + 10 * r) * (S.spacing 0 / S.spacing i) ^ 2 := by
  have hi := S.spacing_pos i
  have hA (b) (hb : b ∈ bondsIn Y) := (le_div_iff₀' hi).1 (hB b hb)
  have hD (σ τ) (h : plaqCorners x σ τ ⊆ Y) :=
    (le_div_iff₀' (sq_pos_of_pos hi)).1 (by rw [mul_div_assoc]; exact hd x σ τ h :
      ‖Dfw (S.spacing 0 : ℂ) U σ (B τ) x‖ ≤ 2 * r / S.spacing i ^ 2)
  have hAd (b) (hb : b ∈ bondsIn Y) (Z : Matrix (Fin N) (Fin N) ℂ) :
      ‖Ad (U b.1 b.2) Z‖ ≤ 2 * ‖Z‖ := by
    rw [G.opNorm_Ad (hU b hb)]
    linarith [norm_nonneg Z]
  obtain ⟨h₀, hμ, hν, hμν⟩ := plaqCorners_subset_iff.1 hx
  have hνμ : x + unit _ ν + unit _ μ ∈ Y := by rwa [add_right_comm]
  have hm := (MovedPlaquette.moved_plaquette_cfg (NeZero.pos N) U B μ ν x
    (S.spacing_pos 0) (S.spacing_monotone (Nat.zero_le i)) ha hr.1
    (hAd (μ, x) (mem_bondsIn.2 ⟨h₀, hμ⟩)) (hAd (ν, x) (mem_bondsIn.2 ⟨h₀, hν⟩))
    ((hs_le_opNorm (NeZero.pos N) _).trans hp)
    (hA (μ, x) (mem_bondsIn.2 ⟨h₀, hμ⟩))
    (hA (ν, _) (mem_bondsIn.2 ⟨hμ, hμν⟩)) (hA (μ, _) (mem_bondsIn.2 ⟨hν, hνμ⟩))
    (hA (ν, x) (mem_bondsIn.2 ⟨h₀, hν⟩)) (hD μ ν hx)
    (hD ν μ (by rwa [plaqCorners_comm])) hsm hr.2).2
  rw [DirectAction.move_eq_expMul] at hm
  exact (norm_sub_le_norm_sub_add_norm_sub _ (plaq U μ ν x).val _).trans
    ((add_le_add hm hp).trans_eq (by ring))

/-- Core `prop:lower-scale-chain`, cases (a) and (b). Use (S1) in the unit aᵢ
and undo the real gauge by invariance of the operator norm. -/
theorem IsSmoothPair.norm_plaq_sub_one_le {J : Form1 N S.size}
    (H : IsSmoothPair G j β (S.spacing j / S.spacing i) t β' (PairOn.ofConfig Y U J))
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 512)) (hx : plaqCorners x μ ν ⊆ Y) :
    ‖(plaq U μ ν x).val - 1‖ ≤ 10 * t * (S.spacing 0 / S.spacing i) ^ 2 := by
  obtain ⟨u, A, F, h⟩ := H
  have hu : EqOnBondsIn Y (U.gauge fun y ↦ u y) (expMul (S.spacing 0) A 1) := by
    intro b hb
    rw [expMul, Pi.one_apply, Pi.one_apply, mul_one]
    exact h.U_eq ⟨b, hb⟩
  have hA := BaseSmooth.field_of_rep h (S.spacing_pos i)
  have hm := norm_plaq_expMul_sub_one_le (G := G) (U := 1)
    (fun _ _ ↦ G.carrier.one_mem) hA.norm_le hA.grad (le_refl 0) (by norm_num) ht hx
    (by rw [plaq_one, Units.val_one, sub_self, norm_zero, zero_mul])
  rw [zero_add, ← plaq_congr_of_bondsIn hu hx, plaq_gauge_sub_one, G.opNorm_Ad (u x).2] at hm
  exact hm

end Plaquettes

variable {C : CubeSystem} {P : Type*} {hG : G.LieInput} {Q : Finset (Site C.size)}
  {A : TermArgument N C.size P}

/-- Cases (a) and (b) of Core `prop:lower-scale-chain` at one argument. On a cube
containing the reading set we have the data of `lem:base-smooth`. For a frame or
a minimiser with its own current the forms F may be zero. The bound t is t_*,
common to the cells, whereas the three input constants may depend on the read. -/
structure TermArgument.BaseRead (hG : G.LieInput) (Q : Finset (Site C.size))
    (j i : ℕ) (β t β' : ℝ) (A : TermArgument N C.size P) where
  /-- Region of the common unit aᵢ. -/
  Y : Finset (Site C.size)
  contains : Q ⊆ Y
  paths : IsGeodesicallyConvexAt Y (C.spacing i)
  /-- Smoothness constant of the real gauge field. -/
  s : ℝ
  /-- Size of the move to the base. -/
  τ : ℝ
  /-- Size of the forms of the difference from the current. -/
  d : ℝ
  hs : s ∈ Set.Ioc (0 : ℝ) 1
  hτ : τ ∈ Set.Ioc (0 : ℝ) 1
  hd : d ∈ Set.Ioc (0 : ℝ) 1
  small : s + τ ≤ 1 / 16
  bound : (base_smooth hG).choose * (s + τ + d) ≤ t
  /-- The gauge field U of (a) or U_R of (b). -/
  U : Config N C.size
  /-- The field of the base over U. -/
  B : Form1 N C.size
  /-- Forms for the difference from the current. -/
  F : SecondEntryForms N C.size
  real_base : ∀ b ∈ bondsIn Y, U b.1 b.2 ∈ G.carrier
  smooth : IsSmoothPair G j β (C.spacing j / C.spacing i) s β'
    (PairOn.ofCurrent (C.spacing 0) hG Y U)
  move : BaseSmooth.Move hG Y (C.spacing i) β τ U B A.config
  entry : F.IsFormOf G (C.spacing 0) U Y fun b ↦ A.entry b.1.1 b.1.2 -
    current (C.spacing 0) hG A.config b.1.1 b.1.2
  size : F.HasBaseSize U Y (C.spacing i) β d

/-- The smoothness step of Core `prop:lower-scale-chain`, cases (a) and (b).
Use `lem:base-smooth` before restricting to the set of the term. -/
theorem TermArgument.BaseRead.isSmoothPair
    (H : A.BaseRead (C := C) hG Q j i β t β') (hj : j ∈ Set.Icc 1 C.k)
    (hji : j ≤ i) (hβ : β ∈ Set.Ioc (0 : ℝ) 1) (hβ' : β' ∈ Set.Ioc (0 : ℝ) β) :
    IsSmoothPair G j β (C.spacing j / C.spacing i) t β' (A.pairOn Q) := by
  obtain ⟨u, V, F₀, h⟩ := H.smooth
  have hb := (base_smooth hG).choose_spec
  obtain ⟨V', F', h'⟩ := hb.2 (J := A.entry) hj (C.spacing_monotone hji) H.paths H.hs H.hτ
    H.hd H.small hβ hβ' H.real_base h H.move H.entry H.size
  have ht₀ := mul_nonneg hb.1.le (add_nonneg (add_nonneg H.hs.1.le H.hτ.1.le) H.hd.1.le)
  exact ⟨u, V', F', (h'.mono (div_nonneg (C.spacing_pos j).le (C.spacing_pos i).le)
    le_rfl ht₀ H.bound hβ.1.le hβ'.1.le).restrict H.contains⟩

/-- Case (c) of Core `prop:lower-scale-chain` for a coupling term. Only (E3)
is needed over the smooth real base. The extra smallness of 10s is the base
plaquette test in `cor:moved-plaquette`. -/
def TermArgument.IsMovedCouplingRead (hG : G.LieInput) (Q : Finset (Site C.size))
    (j i : ℕ) (β r β' : ℝ) (A : TermArgument N C.size P) : Prop :=
  ∃ s ∈ Set.Icc (0 : ℝ) (1 / 512), Real.sqrt N * (10 * s) ≤ 1 / 512 ∧
    ∃ (U : Config N C.size) (B : Form1 N C.size),
      (∀ b ∈ bondsIn Q, U b.1 b.2 ∈ G.carrier) ∧
      IsSmoothPair G j β (C.spacing j / C.spacing i) s β'
        (PairOn.ofCurrent (C.spacing 0) hG Q U) ∧
      EqOnBondsIn Q A.config (expMul (C.spacing 0) B U) ∧
      IsFieldOfSize C.toScales U Q i r B

/-- The coupling plaquette at P in Core `prop:lower-scale-chain`. Apply
`cor:moved-plaquette` first in the smooth gauge and then to the (E3) move. -/
theorem TermArgument.IsMovedCouplingRead.norm_plaq_sub_one_le
    (H : A.IsMovedCouplingRead (C := C) hG Q j i β r β') (hr : r ∈ Set.Icc (0 : ℝ) (1 / 512))
    {x : Site C.size} {μ ν : Fin 4} (hx : plaqCorners x μ ν ⊆ Q) :
    ‖(plaq A.config μ ν x).val - 1‖ ≤ 1 / 2 * (C.spacing 0 / C.spacing i) ^ 2 := by
  obtain ⟨s, hs, hsm, U, B, hU, H, he, hB⟩ := H
  rw [plaq_congr_of_bondsIn he hx]
  have hi := C.spacing_pos i
  refine (norm_plaq_expMul_sub_one_le (B := B) hU
    (fun b hb ↦ (le_div_iff₀' hi).2 (hB.A_le b hb)) ?_
    (by linarith [hs.1]) hsm hr hx (H.norm_plaq_sub_one_le hs hx)).trans
      (mul_le_mul_of_nonneg_right (by linarith [hs.2, hr.2]) (sq_nonneg _))
  intro y σ τ hy
  have h := (le_div_iff₀' (sq_pos_of_pos hi)).2 (hB.grad_le y σ τ hy)
  exact h.trans (by linarith [norm_nonneg (Dfw (C.spacing 0 : ℂ) U σ (B τ) y)])

namespace TermAction

variable {T : TermAction N C P} {ℓ : Label C n} {hj : j ≤ C.k}
  {z : (C.cells j hj).Idx} {Pp : PairSpaceParams N C G}

/-- **Core `def:evaluation-pairs` (E1) on the set of the term.** The cutoff
forces the base corner into Ωⱼ, so the layer factor at order j is one. -/
theorem hasSmallPlaquettesAt_of_mem_layerPairSpace {α₀ α₁ : ℕ → ℝ} {ε : ℝ}
    (hφ : ℓ.IsCutoff j hj (T.cutoff j))
    (hQ : ∀ x, (C.cells j hj).hat z x ≠ 0 → ∀ μ ν : Fin 4, μ < ν → plaqCorners x μ ν ⊆ Q)
    (hA : A.pairOn Q ∈ layerPairSpace Pp ℓ.Ω j Q α₀ α₁)
    (hε : Real.sqrt N * α₀ j ≤ ε) : T.HasSmallPlaquettesAt z ε A := by
  obtain ⟨U, V, F, h⟩ := hA
  intro x hx μ ν hμν
  have hp := hQ x (right_ne_zero_of_mul hx) μ ν hμν
  have hxΛ : x ∈ ℓ.Λ j := by_contra fun hn ↦ hx (mul_eq_zero_of_left (hφ.eq_zero x hn) _)
  have hl : x ∈ layerOf ℓ.Ω j Q j := by
    rw [layerOf_self]
    exact mem_inter.2 ⟨hp (mem_plaqCorners_self _ _ _), ℓ.Λ_subset_Ω j hxΛ⟩
  have hpl := h.plaq_pair_le j le_rfl x μ ν hμν.ne hp hl
  simp only [LayerBounds.ofRadii_plaq, layerFactor_self, one_mul, TermArgument.pairOn,
    plaq_congr_of_bondsIn (PairOn.toConfig_ofConfig _ _) hp] at hpl
  refine (opNorm_le_sqrt_mul_hs _).trans
    ((mul_le_mul_of_nonneg_left hpl (Real.sqrt_nonneg _)).trans ?_)
  rw [← mul_assoc, C.spacing_zero_div_sq_eq_inv, C.cells_side, Nat.cast_pow,
    pow_right_comm, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hε (by positivity)

/-- Core `prop:lower-scale-chain` at a coupling term in a layer i ≥ j + 2.
The alternative concerns only the argument at this particular read. -/
theorem hasSmallPlaquettesAt_of_fine (hj₁ : 1 ≤ j) (hji : j ≤ i)
    (hβ : β ∈ Set.Ioc (0 : ℝ) 1) (hβ' : β' ∈ Set.Ioc (0 : ℝ) β)
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 512)) (hr : r ∈ Set.Icc (0 : ℝ) (1 / 512))
    (H : Nonempty (A.BaseRead (C := C) hG (T.termSites ℓ (.coupling j hj z)) j i β t β') ∨
      A.IsMovedCouplingRead (C := C) hG (T.termSites ℓ (.coupling j hj z)) j i β r β') :
    T.HasSmallPlaquettesAt z (1 / 2 * ((C.L : ℝ) ^ (i - j))⁻¹ ^ 2) A := by
  intro x hx μ ν hμν
  have hp : plaqCorners x μ ν ⊆ T.termSites ℓ (.coupling j hj z) :=
    plaqCorners_subset_of_hat_ne_zero
      (Nat.le_of_dvd (C.pi j hj).side_pos (C.cells_side_dvd_pi hj))
      (right_ne_zero_of_mul hx) hμν
  suffices ‖(plaq A.config μ ν x).val - 1‖ ≤ 1 / 2 * (C.spacing 0 / C.spacing i) ^ 2 by
    refine this.trans_eq ?_
    rw [C.spacing_zero_div_sq_eq_pow_mul hji, C.spacing_zero_div_sq_eq_inv, C.cells_side,
      Nat.cast_pow, ← inv_pow, pow_right_comm _ 2 (i - j), pow_right_comm _ 2 j,
      inv_pow, inv_pow, ← mul_assoc, ← div_eq_mul_inv]
  rcases H with h | h
  · exact ((h.some.isSmoothPair ⟨hj₁, hj⟩ hji hβ hβ').norm_plaq_sub_one_le ht hp).trans
      (mul_le_mul_of_nonneg_right (by linarith [ht.2]) (sq_nonneg _))
  · exact h.norm_plaq_sub_one_le hr hp

/-- **Core `def:lower-cells` and `lem:restriction`.** Only the part of the
cell term's set inside Λⱼ is read by the regular terms, even in the collar. -/
theorem isTermDefinedAt_cell_of_mem_pairSpace {α₀ α₁ : ℝ} {q : (C.pi j hj).Idx}
    {𝔓 : (k : ℕ) → (hk : k ≤ C.k) → PairSets N (C.pi k hk)}
    (h : A.pairOn _ ∈ pairSpace Pp j (T.termSites ℓ (.cell j hj q) ∩ ℓ.Λ j) α₀ α₁ α₀) :
    T.IsTermDefinedAt ℓ
      (fun k hk X ↦ pairSpace Pp k ((C.pi k hk).unionSites X) α₀ α₁ α₀) 𝔓 (.cell j hj q) A := by
  intro z hz _ X hX
  have hΛ := (mem_filter.1 (mem_filter.1 hX).1).2.2
  exact PairOn.restrict_mem_pairSpace h
    (subset_inter (Label.unionSites_subset_lowerCellCube (mem_pointsIn.1 hz) hX) hΛ) hj

/-- The inputs of "The smoothness of the pairs" in Core `prop:lower-scale-chain`.
Membership on the sets of the terms comes from `cor:left-behind-pairs`.
The radii are those of `prop:chain-membership`. In the fine cases we use
`lem:base-smooth` or the move of the argument P, separately at every read.
The second-family data include the coordinate families of `lem:trivial-coordinates`
only below the diameter cutoff. -/
structure LowerScalePairs (T : TermAction N C P) (ℓ : Label C n) (hG : G.LieInput)
    (𝒜 : TermIndex C → Set (TermArgument N C.size P)) (Δ : (C.pi n ℓ.ord_le).Idx)
    (Pp : PairSpaceParams N C G) (S : DensitySpaces N C) (R : EvaluationRadii)
    (𝓚 : ConstructionClasses C G) (α₀ α₁ t β' cδ : ℝ) : Prop where
  /-- Regular pair space on the part read by the first family. -/
  regular : ∀ j (hj : j ≤ C.k), 1 ≤ j → j < n →
    ∀ q ∈ (C.pi j hj).inner ((C.pi n ℓ.ord_le).sites Δ), ∀ A ∈ 𝒜 (.cell j hj q),
      A.pairOn _ ∈ pairSpace Pp j (T.termSites ℓ (.cell j hj q) ∩ ℓ.Λ j) α₀ α₁ α₀
  /-- Cases (a) and (b) on a deep cell and the explicit conditions elsewhere. -/
  cell : ∀ j (hj : j ≤ C.k), 1 ≤ j → j < n →
    ∀ q ∈ (C.pi j hj).inner ((C.pi n ℓ.ord_le).sites Δ), ∀ A ∈ 𝒜 (.cell j hj q),
      if j + 2 ≤ ℓ.cellLayer hj q then
        Nonempty (A.BaseRead (C := C) hG (ℓ.lowerCellCube hj q) j (ℓ.cellLayer hj q) Pp.βd t β')
      else A.pairOn _ ∈ layerPairSpace Pp ℓ.Ω j (ℓ.lowerCellCube hj q) R.ρ₀ R.ρ₁
  /-- On the set of a second-family term the reads belong to 𝔈ⱼ(X; θρ). -/
  second : ∀ j (hj : j ≤ C.k), 1 ≤ j → j < n →
    ∀ z ∈ (C.cells j hj).pointsIn ((C.pi n ℓ.ord_le).sites Δ),
      (C.cells j hj).centre z ∈ ℓ.innerΛ j hj → ∀ X ∈ ℓ.baseDomains hj z,
        ∀ A ∈ 𝒜 (.second j hj z X), A.pairOn _ ∈
          scaledConstructionPairs Pp C.domainSites R 𝓚 ℓ.Ω j (T.termSites ℓ (.second j hj z X))
  /-- The holomorphic families in (a)–(c) with a common upper bound at each X. -/
  families : ∀ j (hj : j ≤ C.k), 1 ≤ j → ∀ hjn : j < n, ∀ i ≤ n, j + 2 ≤ i →
    ∀ z ∈ (C.cells j hj).pointsIn (layerOf ℓ.Ω n ((C.pi n ℓ.ord_le).sites Δ) i),
      (C.cells j hj).centre z ∈ ℓ.innerΛ j hj → ∀ X ∈ ℓ.baseDomains hj z,
        ∃ s ∈ Set.Ioc (0 : ℝ) 1, C.finerDiameter X ≤ cδ * (C.L : ℝ) ^ (i - j) →
          S.MixedSecondFineFamilies hG
            (C.unionSites_subset_trivialBox (le_trans hjn ℓ.ord_le) X)
            i Pp.βd ((C.L : ℝ) ^ (i - j))⁻¹ s (finerWeight N C.L R.CJ (R.ρ₂ j))
            (𝒜 (.second j hj z X))
  /-- The coupling also reads P, for which we need only the field of (E3). -/
  coupling : ∀ j (hj : j ≤ C.k), 1 ≤ j → j < n → ∀ i ≤ n,
    ∀ z ∈ (C.cells j hj).pointsIn (layerOf ℓ.Ω n ((C.pi n ℓ.ord_le).sites Δ) i),
      ∀ A ∈ 𝒜 (.coupling j hj z),
        if j + 2 ≤ i then
          Nonempty (A.BaseRead (C := C) hG (T.termSites ℓ (.coupling j hj z)) j i Pp.βd t β') ∨
          A.IsMovedCouplingRead (C := C) hG (T.termSites ℓ (.coupling j hj z)) j i Pp.βd (R.ρ₁ i) β'
        else A.pairOn _ ∈ layerPairSpace Pp ℓ.Ω j (T.termSites ℓ (.coupling j hj z)) R.ρ₀ R.ρ₁

end TermAction

/-- Inclusion from Core `cor:sets-second-family` on the interior domains used
in `prop:lower-scale-chain`. The derived sets are parameters of `DensitySpaces`,
so the inclusion for the chosen classes of formations is an input. -/
def DensitySpaces.ContainsLowerPairs (S : DensitySpaces N C) (ℓ : Label C n)
    (Pp : PairSpaceParams N C G) (R : EvaluationRadii) (𝓚 : ConstructionClasses C G) : Prop :=
  ∀ j (hj : j ≤ C.k), 1 ≤ j → j < n → ∀ X ∈ Cubes.domains (C.pi j hj).num,
    (C.pi j hj).unionSites X ⊆ ℓ.Λ j →
      scaledConstructionPairs Pp C.domainSites R 𝓚 ℓ.Ω j ((C.pi j hj).unionSites X) ⊆
        S.derived j hj X

namespace TermAction.LowerScalePairs

variable {T : TermAction N C P} {ℓ : Label C n} {Pp : PairSpaceParams N C G}
  {S : DensitySpaces N C} {R : EvaluationRadii} {𝓚 : ConstructionClasses C G}
  {𝒜 : TermIndex C → Set (TermArgument N C.size P)} {Δ : (C.pi n ℓ.ord_le).Idx}
  {α₀ α₁ cδ : ℝ}

/-- **The pairs of Core `prop:lower-scale-chain` give a lower-scale reading**, if the pairs of the
arguments of the second-family terms lie in the sets of the second family. For an argument which is
a move of a real root this is `exists_ofCurrent_move_mem_derived`; for all the pairs of the
constructions it is `DensitySpaces.ContainsLowerPairs` (`lowerScaleReading`).
At i = j + 1 use √N ρ₀,ⱼ ≤ 1/(2L²) in (E1). At i ≤ j the required bound is
only 1/2. At i ≥ j + 2 use the small constants in the unit aᵢ. -/
theorem lowerScaleReading_of_mem [CompactSpace G.carrier] (hsimple : G.IsSimple)
    {D : DensityCouplings N C} {c : DensityConstants C G} (hD : D.IsRegularUpTo c S n)
    (H : T.LowerScalePairs ℓ hG 𝒜 Δ Pp S R 𝓚 α₀ α₁ t β' cδ) (a : ℂ)
    (hφ : ℓ.AreCutoffs T.cutoff)
    (hmem : ∀ j (hj : j ≤ C.k), 1 ≤ j → j < n →
      ∀ z ∈ (C.cells j hj).pointsIn ((C.pi n ℓ.ord_le).sites Δ),
        (C.cells j hj).centre z ∈ ℓ.innerΛ j hj → ∀ X ∈ ℓ.baseDomains hj z,
          ∀ A ∈ 𝒜 (.second j hj z X), A.pairOn _ ∈ S.derived j hj X)
    (hβ' : β' ∈ Set.Ioc (0 : ℝ) Pp.βd) (hcδ : cδ ≤ 1)
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 512))
    (h₀ : ∀ j, 1 ≤ j → j < n → Real.sqrt N * R.ρ₀ j ≤ 1 / 2 * (C.L : ℝ)⁻¹ ^ 2)
    (h₁ : ∀ i ≤ n, 3 ≤ i → R.ρ₁ i ≤ 1 / 512) :
    T.LowerScaleReading D ℓ G a hG 𝒜 Δ
      (fun k hk X ↦ pairSpace Pp k ((C.pi k hk).unionSites X) α₀ α₁ α₀)
      S.derived Pp.βd t β' c.κ cδ c.Ec (fun j ↦ finerWeight N C.L R.CJ (R.ρ₂ j)) := by
  have hd : Pp.βd ∈ Set.Ioc (0 : ℝ) 1 := ⟨Pp.βd_pos, Pp.βd_lt_one.le⟩
  have hL : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have hhalf (j) (hj₁ : 1 ≤ j) (hjn : j < n) : Real.sqrt N * R.ρ₀ j ≤ 1 / 2 :=
    (h₀ j hj₁ hjn).trans (mul_le_of_le_one_right (by norm_num)
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hL)))
  refine
    { cell_defined := fun j hj hj₁ hjn q hq A hA ↦
        isTermDefinedAt_cell_of_mem_pairSpace (H.regular j hj hj₁ hjn q hq A hA)
      cell_smooth := ?_
      cell_plaq := ?_
      second_defined := ?_
      second_fine := second_fine_of_mixed hsimple hD T ℓ a hG 𝒜 Δ ⟨hd.1.le, hd.2⟩
        R.CJ R.ρ₂ hcδ H.families
      coupling_plaq := ?_ }
  · intro j hj hj₁ hjn q hq hi A hA
    have h := H.cell j hj hj₁ hjn q hq A hA
    rw [ite_eq_left hi] at h
    have hji : j ≤ ℓ.cellLayer hj q := by omega
    rw [← C.spacing_div_spacing_eq_inv_pow hji]
    exact h.some.isSmoothPair ⟨hj₁, hj⟩ hji hd hβ'
  · intro j hj hj₁ hjn q hq hi A hA z hz
    have h := H.cell j hj hj₁ hjn q hq A hA
    rw [ite_eq_right hi.not_ge] at h
    exact hasSmallPlaquettesAt_of_mem_layerPairSpace (hφ j hj hj₁ hjn.le)
      (fun _ hx μ ν _ ↦ Label.plaqCorners_subset_lowerCellCube (mem_pointsIn.1 hz) hx μ ν)
      h (hhalf j hj₁ hjn)
  · exact hmem
  · intro j hj hj₁ hjn i hi z hz A hA
    have h := H.coupling j hj hj₁ hjn i hi z hz A hA
    split_ifs at h with hji
    · exact hasSmallPlaquettesAt_of_fine hj₁ (by omega) hd hβ' ht
        ⟨(R.ρ₁_pos i).le, h₁ i hi (by omega)⟩ h
    refine hasSmallPlaquettesAt_of_mem_layerPairSpace (hφ j hj hj₁ hjn.le)
      (fun _ hx _ _ hμν ↦ plaqCorners_subset_of_hat_ne_zero
        (Nat.le_of_dvd (C.pi j hj).side_pos (C.cells_side_dvd_pi hj)) hx hμν) h ?_
    rcases le_or_gt i j with hij | hij
    · simpa [Nat.sub_eq_zero_of_le hij] using hhalf j hj₁ hjn
    · simpa [show i - j = 1 by omega] using h₀ j hj₁ hjn

/-- **The pairs of Core `prop:lower-scale-chain` give a lower-scale reading**, if the sets of the
second family contain the pairs of the constructions on the interior domains
(`cor:sets-second-family`). -/
theorem lowerScaleReading [CompactSpace G.carrier] (hsimple : G.IsSimple)
    {D : DensityCouplings N C} {c : DensityConstants C G} (hD : D.IsRegularUpTo c S n)
    (H : T.LowerScalePairs ℓ hG 𝒜 Δ Pp S R 𝓚 α₀ α₁ t β' cδ) (a : ℂ)
    (hφ : ℓ.AreCutoffs T.cutoff) (hP : S.ContainsLowerPairs ℓ Pp R 𝓚)
    (hβ' : β' ∈ Set.Ioc (0 : ℝ) Pp.βd) (hcδ : cδ ≤ 1)
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 512))
    (h₀ : ∀ j, 1 ≤ j → j < n → Real.sqrt N * R.ρ₀ j ≤ 1 / 2 * (C.L : ℝ)⁻¹ ^ 2)
    (h₁ : ∀ i ≤ n, 3 ≤ i → R.ρ₁ i ≤ 1 / 512) :
    T.LowerScaleReading D ℓ G a hG 𝒜 Δ
      (fun k hk X ↦ pairSpace Pp k ((C.pi k hk).unionSites X) α₀ α₁ α₀)
      S.derived Pp.βd t β' c.κ cδ c.Ec (fun j ↦ finerWeight N C.L R.CJ (R.ρ₂ j)) := by
  refine H.lowerScaleReading_of_mem hsimple hD a hφ (fun j hj hj₁ hjn z hz hzΛ X hX A hA ↦ ?_)
    hβ' hcδ ht h₀ h₁
  obtain ⟨hdX, -, hΛ⟩ := mem_filter.1 hX
  exact hP j hj hj₁ hjn X hdX hΛ (H.second j hj hj₁ hjn z hz hzΛ X hX A hA)

/-- The constant identity configuration satisfies the hypotheses of
`lem:base-smooth` on the whole torus for every positive t_*. -/
private theorem identity_base (ht : 0 < t) (hU : A.config = 1) (hJ : A.entry = 0) :
    Nonempty (A.BaseRead (C := C) hG Q j i β t β') := by
  let b := (base_smooth hG).choose
  have hb : 0 < b := (base_smooth hG).choose_spec.1
  let s := min (1 / 32) (t / (3 * b))
  have hs : 0 < s := by unfold s; positivity
  have hs₁ : s ≤ 1 / 32 := min_le_left _ _
  have hs' : s ∈ Set.Ioc (0 : ℝ) 1 := ⟨hs, by linarith⟩
  have hi := C.spacing_pos i
  have hj := C.spacing_pos j
  have ha := C.spacing_pos 0
  have zero (p : Site C.size → Prop) (e : ℝ) :
      BaseComponent (1 : Config N C.size) p (C.spacing i) e s 0 := by
    constructor
    · intro x _
      simpa using by positivity
    · intro x y _ _ _ _ γ _
      simpa [Ad] using by positivity
  refine ⟨{ Y := univ
            contains := subset_univ _
            paths := fun _ _ _ _ _ _ _ ↦ mem_univ _
            s := s
            τ := s
            d := s
            hs := hs'
            hτ := hs'
            hd := hs'
            small := by linarith
            bound := ?_
            U := 1
            B := 0
            F := 0
            real_base := fun _ _ ↦ G.carrier.one_mem
            smooth := ?_
            move := ?_
            entry := ?_
            size := ⟨fun _ _ ↦ zero _ _, zero _ _, fun _ _ ↦ by simpa using by positivity⟩ }⟩
  · have h := (le_div_iff₀ (by positivity : 0 < 3 * b)).1
      (show s ≤ t / (3 * b) from min_le_right _ _)
    change b * (s + s + s) ≤ t
    linarith
  · rw [PairOn.ofCurrent_one]
    exact ⟨1, 0, 0, IsSmoothPairRep.trivial G (by positivity) hs.le⟩
  · rw [hU]
    refine ⟨fun _ _ ↦ by rw [expMul_zero_left], fun _ _ ↦ G.lie_subset_lieC G.zero_mem_lie,
      fun _ _ ↦ by simpa using by positivity, ?_, fun _ _ ↦ by
        rw [current_one]; simpa using by positivity⟩
    intro μ ν
    have he : Dfw (C.spacing 0 : ℂ) 1 μ ((0 : Form1 N C.size) ν) = 0 := by
      funext x
      simp [Dfw, Ad]
    rw [he]
    exact zero _ _
  · simp only [hJ, hU, current_one, Pi.zero_apply, sub_zero]
    exact SecondEntryForms.isFormOf_zero _ _ _ _

/-- The identity realizes `LowerScalePairs` for any positive t_* and nonnegative
regular radii. At every finer domain passing the cutoff, the origin of the
coordinate family of `lem:trivial-coordinates` gives the constant family.
The fields and pending variables play no role. -/
theorem of_identity (ht : 0 < t) (h₀ : 0 ≤ α₀) (h₁ : 0 ≤ α₁)
    (hU : A.config = 1) (hJ : A.entry = 0)
    (hc : ∀ j (hj : j ≤ C.k), 1 ≤ j → ∀ hjn : j < n, ∀ i ≤ n, j + 2 ≤ i →
      ∀ z ∈ (C.cells j hj).pointsIn (layerOf ℓ.Ω n ((C.pi n ℓ.ord_le).sites Δ) i),
        (C.cells j hj).centre z ∈ ℓ.innerΛ j hj → ∀ X ∈ ℓ.baseDomains hj z,
          C.finerDiameter X ≤ cδ * (C.L : ℝ) ^ (i - j) →
            ∃ w : QWeights, w.Le N (finerWeight N C.L R.CJ (R.ρ₂ j)) ∧
              IsTrivialCoordinateFamily hG C ((C.pi j hj).unionSites X)
                (C.trivialBox (le_trans hjn ℓ.ord_le) X) j Pp.βd w
                (S.families j hj X) (S.derived j hj X)) :
    T.LowerScalePairs ℓ hG (fun _ ↦ {A}) Δ Pp S R 𝓚 α₀ α₁ t β' cδ := by
  have he (Y) : A.pairOn Y = .trivial := by
    rw [TermArgument.pairOn, hU, hJ, PairOn.ofConfig_one_zero]
  have hl (j Y) : A.pairOn Y ∈ layerPairSpace Pp ℓ.Ω j Y R.ρ₀ R.ρ₁ := by
    rw [he]
    exact PairOn.trivial_mem_layerPairSpace (fun m _ ↦ (R.ρ₀_pos m).le)
      (fun m _ ↦ (R.ρ₁_pos m).le)
  constructor
  · rintro j hj _ _ q _ _ rfl
    rw [he]
    exact PairOn.trivial_mem_pairSpace h₀ h₁ h₀
  · rintro j hj _ _ q _ _ rfl
    split_ifs
    · exact identity_base ht hU hJ
    · exact hl _ _
  · rintro j hj _ _ z _ _ X hX _ rfl
    rw [he]
    exact trivial_mem_scaledConstructionPairs
      ((C.unionSites_mem_domainSites hj).2 (Cubes.mem_domains.1 (mem_filter.1 hX).1)) hj
  · intro j hj hj₁ hjn i hi hji z hz hzΛ X hX
    refine ⟨1, ⟨one_pos, le_rfl⟩, fun hδ ↦ ?_⟩
    obtain ⟨w, hw, h⟩ := hc j hj hj₁ hjn i hi hji z hz hzΛ X hX hδ
    refine ⟨⟨w, hw, h⟩, ?_⟩
    rintro _ rfl
    rw [he]
    exact Or.inl ⟨1, ⟨one_pos, le_rfl⟩, β', SmoothSecondRead.trivial _ (by positivity)
      zero_le_one h⟩
  · rintro j hj _ _ i _ z _ _ rfl
    split_ifs
    · exact Or.inl (identity_base ht hU hJ)
    · exact hl _ _

/-- **The pairs of the lower scales exist at order two**, for arbitrary derived sets: the trivial
datum at the scale `j = 1`. -/
theorem lowerScalePairs_singleton_two {ℓ₂ : Label C 2} {Δ₂ : (C.pi 2 ℓ₂.ord_le).Idx} (p : P)
    (ht : 0 < t) (h₀ : 0 ≤ α₀) (h₁ : 0 ≤ α₁) :
    T.LowerScalePairs ℓ₂ hG (fun _ ↦ {⟨1, 0, 0, p, 1, 0⟩}) Δ₂ Pp S R 𝓚 α₀ α₁ t β' cδ := by
  apply of_identity ht h₀ h₁ rfl rfl
  intro j hj hj₁ hjn i hi hji
  omega

omit [NeZero N] in
/-- **The moved coupling can be read at the trivial field**, in every layer. -/
theorem isMovedCouplingRead_of_config_eq_one (hU : A.config = 1) (hr : 0 ≤ r) :
    A.IsMovedCouplingRead (C := C) hG Q j i β r β' := by
  refine ⟨0, ⟨le_rfl, by norm_num⟩, by norm_num, 1, 0, fun _ _ ↦ G.carrier.one_mem, ?_,
    ?_, IsFieldOfSize.zero hr⟩
  · rw [PairOn.ofCurrent_one]
    exact ⟨1, 0, 0, IsSmoothPairRep.trivial G
      (div_nonneg (C.spacing_pos j).le (C.spacing_pos i).le) le_rfl⟩
  · rw [hU, expMul_zero_left]

end TermAction.LowerScalePairs

open RetainedSmallField

variable [CompactSpace G.carrier] [ConnectedSpace G.carrier]

open Classical in
/-- **Core `eq:lower-scale-chain` from the pairs of the three cases.** The uniform
constants precede the system, label and cube. Use the diameter cutoff min(cδ, 1)
to fit the trivial-coordinate box, as in `lem:finer-sum`. -/
theorem exists_lowerScaleChain_le_of_pairs (hsimple : G.IsSimple) {L : ℕ} (hL : 49 ≤ L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) {βd : ℝ}
    (hβd : βd ≤ P₀.βb) (Br : ℝ) (mc eM : ℕ) (K : DensityConstructionConstants)
    (hκ : polarisationKappa ≤ K.κ) {cg CJ cρ cδ Cβc : ℝ} (hcg : 0 < cg) (hJ : 0 ≤ CJ)
    (hcρ : 0 < cρ) (hcδ : 0 < cδ) (hCβc : 0 ≤ Cβc) :
    ∃ cD : ℝ, 0 < cD ∧ ∀ β' ∈ Set.Ioc 0 βd, ∃ Clow : ℝ, 0 ≤ Clow ∧
      ∀ {a : AdmissibleConstants} {P : ParameterSystem} {ĝ : ℕ → ℝ},
      P.IsAdmissible a ĝ → a.cg = cg → P.L = L → P.eM = eM → ĝ P.k ≤ 1 →
      ∀ c : DensityConstants P.toCubeSystem G, c.minimiser.IsMinimalOrbit c.hr c.hG →
        c.IsConstructionConstants K ĝ →
      ∀ (Pp : PairSpaceParams N P.toCubeSystem G) derivedOver relicFamilies,
        Pp.HasNumbers P₀ βd Br mc → (∀ j hj X, PairOn.trivial ∈ overPairs (derivedOver j hj) X) →
      ∀ {n : ℕ} (D : DensityCouplings N P.toCubeSystem),
        D.IsRegularUpTo c (DensitySpaces.core Pp ĝ derivedOver relicFamilies) n →
      ∀ {ℓr : ℝ}, 32 * (P.M : ℝ) * P.L ^ P.k ≤ ℓr → ℓr ≤ P.size →
        D.HasReferenceCoefficients c K.refCoeff ℓr n →
        (∀ j, 1 ≤ j → j < n → |D.βc j| ≤ Cβc * c.Ec j) →
      ∀ {Pe : Type*} (T : TermAction N P.toCubeSystem Pe) (ℓ : Label P.toCubeSystem n),
        ℓ.Separated → ℓ.AreCutoffs T.cutoff →
      ∀ (Δ : (P.pi n ℓ.ord_le).Idx) (α : ℂ) (hG : G.LieInput)
        (𝒜 : TermIndex P.toCubeSystem → Set (TermArgument N P.size Pe))
        (R : EvaluationRadii) (𝓚 : ConstructionClasses P.toCubeSystem G),
        R.CJ = CJ →
        (∀ j, 1 ≤ j → j < n → cρ * ĝ j ≤ R.ρ₂ j) →
        (∀ j, 1 ≤ j → j < n → Real.sqrt N * R.ρ₀ j ≤ 1 / 2 * (P.L : ℝ)⁻¹ ^ 2) →
        (∀ i ≤ n, 3 ≤ i → R.ρ₁ i ≤ 1 / 512) →
        (DensitySpaces.core Pp ĝ derivedOver relicFamilies).ContainsLowerPairs ℓ Pp R 𝓚 →
      ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 512), (P.M : ℝ) * t ≤ cD →
        T.LowerScalePairs ℓ hG 𝒜 Δ Pp (DensitySpaces.core Pp ĝ derivedOver relicFamilies)
          R 𝓚 c.ᾱ₀ c.ᾱ₁ t β' (min cδ 1) →
        T.IsLowerScaleBounded D ℓ α hG 𝒜 Δ ∧
        ∑ j ∈ univ.filter fun j : Fin n ↦ 1 ≤ (j : ℕ),
          (∑ Q ∈ (P.pi j (j.isLt.le.trans ℓ.ord_le)).inner ((P.pi n ℓ.ord_le).sites Δ),
              T.termSup D ℓ α hG 𝒜 (.cell j (j.isLt.le.trans ℓ.ord_le) Q) +
            ∑ z ∈ (P.cells j (j.isLt.le.trans ℓ.ord_le)).pointsIn ((P.pi n ℓ.ord_le).sites Δ),
              ((∑ X ∈ ℓ.baseDomains (j.isLt.le.trans ℓ.ord_le) z,
                if (P.cells j (j.isLt.le.trans ℓ.ord_le)).centre z ∈
                    ℓ.innerΛ j (j.isLt.le.trans ℓ.ord_le) then
                  T.termSup D ℓ α hG 𝒜 (.second j (j.isLt.le.trans ℓ.ord_le) z X) else 0) +
                T.termSup D ℓ α hG 𝒜 (.coupling j (j.isLt.le.trans ℓ.ord_le) z))) ≤
          Clow * ∑ i : Fin (n + 1),
            (ℓ.toDomainSeq.layerCount ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le)
              ((P.pi n ℓ.ord_le).sites Δ) : ℝ) := by
  obtain ⟨cD, hcD, H⟩ := exists_lowerScaleChain_le hsimple hL hP₀ hβd Br mc eM K hκ
    hcg hJ hcρ (lt_min hcδ one_pos) hCβc
  refine ⟨cD, hcD, fun β' hβ' ↦ ?_⟩
  obtain ⟨Clow, hClow, h⟩ := H β' hβ'
  refine ⟨Clow, hClow, ?_⟩
  intro a P ĝ ha hcga hPL hPM hγ c hc hcK Pp derivedOver relicFamilies hPp htriv n D hD
    ℓr hr hrT hDβ hβc Pe T ℓ hs hφ Δ α hG 𝒜 R 𝓚 hCJ hρ h₀ h₁ hP t ht hMt hread
  refine h ha hcga hPL hPM hγ c hc hcK Pp derivedOver relicFamilies hPp htriv D hD
    hr hrT hDβ hβc T ℓ hs hφ Δ α hG 𝒜 R.ρ₂ hρ t ⟨ht.1, ht.2.trans (by norm_num)⟩ hMt ?_
  have H' := hread.lowerScaleReading hsimple hD α hφ hP (hPp.βd_eq.symm ▸ hβ')
    (min_le_right _ _) ⟨ht.1.le, ht.2⟩ h₀ h₁
  rw [hPp.βd_eq, hcK.κ_eq, hCJ] at H'
  exact H'

end CoreLean.WilsonLoop

end
