module

public import CoreLean.WilsonLoop.Core.FinerMovedPair
public import CoreLean.WilsonLoop.Core.SecondFamilyTerm

/-!
# The second family at the argument P — Core `prop:lower-scale-chain`

## Main statements

`MovedSecondRead` presents a read in case (c) by a holomorphic family over
a fixed smooth gauge field. `RegularFamily.IsRegularAlong.norm_sub_le_of_move`
bounds the subtracted term at such a read by the general estimate of
`prop:finer-second-order`.

## Implementation notes

The radii `r` and `d` stand for ρ₁,ᵢ and ρ₀,ᵢ/C_J, respectively. In addition
to (E4) we ask for holomorphy of the resulting coordinates, as required by
the Lean family estimate. Pointwise existence of the forms in (E4) alone
does not supply this hypothesis.

## References

Core `def:evaluation-pairs` (E3)–(E4), `def:derived-terms`(i),
`prop:finer-second-order`, `prop:lower-scale-chain`, "The second family".
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {C : CubeSystem}
  {Y Z : Finset (Site C.size)} {i j m : ℕ} {β t β' r d s : ℝ}

/-- The moves of a smooth base in Core `prop:lower-scale-chain`, case (c).
The gauge and base are fixed throughout the family of the argument P. -/
structure SecondMoveFamily (hG : G.LieInput) (C : CubeSystem) (Y : Finset (Site C.size))
    (j i : ℕ) (β t β' r d : ℝ) (m : ℕ) where
  /-- The parameters of P and the chain polydiscs. -/
  Ω : Set (Fin m → ℂ)
  /-- The parameter domain is open, as in `prop:finer-second-order`. -/
  isOpen : IsOpen Ω
  /-- Convexity for continuation from the real parameters. -/
  convex : Convex ℝ Ω
  /-- Conjugation preserves the parameter domain. -/
  conj : ∀ z ∈ Ω, star z ∈ Ω
  /-- The gauge field of (E3) and (E4). -/
  U : Config N C.size
  /-- The base takes values in the compact gauge group on the cube. -/
  real_base : ∀ b ∈ bondsIn Y, U b.1 b.2 ∈ G.carrier
  /-- The fixed real gauge of the smooth base. -/
  u : Site C.size → G.carrier
  /-- The logarithm of the transformed base in `def:smooth-pair`. -/
  A : Form1 N C.size
  /-- The forms representing the current of the base. -/
  F₀ : SecondEntryForms N C.size
  /-- Smoothness of the base with its current at h = aⱼ/aᵢ. -/
  base : IsSmoothPairRep j β (C.spacing j / C.spacing i) t β'
    (PairOn.ofCurrent (C.spacing 0 : ℂ) hG Y U) u A F₀
  /-- The pairs P before restriction to the term domain. -/
  pair : (Fin m → ℂ) → PairOn N Y
  /-- The move A′ of (E3). -/
  B : (Fin m → ℂ) → Form1 N C.size
  /-- The forms K, ψ, p of (E4) with respect to U. -/
  F : (Fin m → ℂ) → SecondEntryForms N C.size
  /-- The move equation and the two explicit conditions in the unit aᵢ. -/
  move : ∀ z ∈ Ω, SecondMove G U i β r d (pair z) (B z) (F z)

/-- The quintuple for case (c) of Core `prop:lower-scale-chain`. Its second
coordinate is the logarithm of the transformed configuration. -/
def SecondMoveFamily.coords (M : SecondMoveFamily hG C Y j i β t β' r d m) (z : Fin m → ℂ) :=
  (smoothQuint Y (movedForm (C.spacing 0) (AdF1 (fun x ↦ M.u x) (M.B z)) M.A)
    (SecondMove.forms M.u (M.pair z) (M.F z))).cast C.size_eq_N0

/-- **Core `prop:lower-scale-chain`, case (c)**. The argument is read in a family
satisfying (E3) and (E4) on a cube containing the coordinate box. -/
structure MovedSecondRead (hG : G.LieInput) (C : CubeSystem) {X Z : Finset (Site C.size)}
    (hXZ : X ⊆ Z) (j i : ℕ) (β t β' r d : ℝ) (𝒜 : Set (PolydiscFamily (PairOn N X)))
    (𝔓 : Set (PairOn N X)) (p : PairOn N X) where
  /-- Region of the smooth base in case (c). -/
  Y : Finset (Site C.size)
  /-- The region contains the coordinate box of `def:trivial-coordinates`. -/
  contains : Z ⊆ Y
  /-- Shortest paths in the Hölder comparison of (E4) stay in the region. -/
  paths : IsGeodesicallyConvexAt Y (C.spacing i)
  /-- Number of parameters of the argument and chain polydiscs. -/
  dim : ℕ
  /-- The uniform (E3)–(E4) data. -/
  family : SecondMoveFamily hG C Y j i β t β' r d dim
  /-- The parameter at which P is read. -/
  point : Fin dim → ℂ
  /-- The read lies in the parameter domain. -/
  mem : point ∈ family.Ω
  /-- The argument is complexified, as required by `def:derived-terms`(i). -/
  complex : p.MemComplexified G
  /-- Restriction to the entries used in `def:derived-terms`(i). -/
  agrees : ((family.pair point).restrict (hXZ.trans contains)).EqOnInterior p
  /-- Holomorphy of the quintuple in `prop:finer-second-order`. -/
  analytic : ∀ z ∈ family.Ω, AnQuint family.coords z
  /-- Reality of the product logarithm on the real slice. -/
  real_log : ∀ z ∈ family.Ω, star z = z → ∀ ν x, (family.coords z).B ν x ∈ G.lie
  /-- Reality of the argument on the real slice. -/
  real_pair : ∀ z ∈ family.Ω, star z = z → IsRealPair G ((family.pair z).finerPair C)
  /-- The restriction belongs locally to the families of `def:derived-terms`(i). -/
  along : ∀ z ∈ family.Ω, PairOn.InFamilyAt G 𝒜 𝔓
    (fun w ↦ PairOn.fromFinerPair C X ((family.pair w).finerPair C)) z

variable [NeZero N]

/-- **Core `prop:finer-second-order` at the argument P of `prop:lower-scale-chain`.**
For any common bound `s ≥ secondMoveSize t r d`, use s₁ = hs and s₂ = 3h²s.
Only the first differences of the product logarithm enter. -/
theorem RegularFamily.IsRegularAlong.norm_sub_le_of_move {π c : CubeGrid C.size}
    {E : RegularFamily N π c} {𝔓 : PairSets N π} {E₀ κ h Λ δ : ℝ} {w : QWeights}
    {𝒜 : (X : Finset π.Idx) → Set (PolydiscFamily (PairOn N (π.unionSites X)))}
    (hE : E.IsRegularAlong G 𝒜 𝔓 E₀ κ) (hsimple : G.IsSimple)
    (hji : j < i) (hi : i ≤ C.k) (he : h = C.spacing j / C.spacing i)
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 32)) (hr : 0 ≤ r) (hr' : (1 + 8 * t) * r ≤ 1 / 8)
    (hd : 0 ≤ d) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hs : secondMoveSize t r d ≤ s) (hs₀ : 0 < s)
    {X : Finset π.Idx} (hX : X ∈ Cubes.domains π.num)
    {z : c.Idx} (hz : z ∈ c.pointsIn (π.unionSites X)) (hZ : π.unionSites X ⊆ Z)
    {x₀ crd} (hg : BoxGeom C.seqDom (C.toTorus Z) j δ x₀ crd) (hw : w.Le N Λ)
    (hc : IsTrivialCoordinateFamily hG C (π.unionSites X) Z j β w (𝒜 X) (𝔓 X))
    (hsize : δ * (h * s) ≤ 1 / 2048)
    (hσ : Λ * δ * (3 * h ^ 2 * s + (h * s) ^ 2) ≤ 1 / 4)
    {p : PairOn N (π.unionSites X)}
    (R : MovedSecondRead hG C hZ j i β t β' r d (𝒜 X) (𝔓 X) p) :
    ‖E X p z - E X .trivial z‖ ≤ 8 * (E₀ * Real.exp (-(κ * π.linSize X))) *
      (Λ * δ * (3 * h ^ 2 * s + (h * s) ^ 2)) ^ 2 := by
  subst h
  have hf := hE.trivTerm hX hz hZ hc
  have hj := hji.le.trans hi
  have hp := div_pos (C.spacing_pos j) (C.spacing_pos i)
  have h₃ : 3 * (C.spacing j / C.spacing i) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ (C.spacing_pos i), one_mul]
    refine le_trans ?_ (C.spacing_monotone (show j + 1 ≤ i from hji))
    rw [C.spacing_succ]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast C.three_le_L) (C.spacing_pos j).le
  have hh : C.spacing j / C.spacing i ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.le, by linarith⟩
  have hδ : 0 < δ := zero_lt_one.trans_le hg.one_le
  have hΛ := hw.pos
  have hnum : FinerSize δ (C.spacing j / C.spacing i * s)
      (3 * (C.spacing j / C.spacing i) ^ 2 * s) :=
    ⟨by positivity, by linarith only [mul_le_mul_of_nonneg_right h₃ (mul_pos hp hs₀).le], hsize⟩
  have hw' := hw.small (M := δ * (3 * (C.spacing j / C.spacing i) ^ 2 * s +
    (C.spacing j / C.spacing i * s) ^ 2)) (by positivity) (mul_assoc _ _ _).symm.le
    (by positivity) hσ
  have rep (y) (hy : y ∈ R.family.Ω) :=
    (R.family.move y hy).rep hG R.paths (by omega) ht hr hr' hd hβ hs
      R.family.real_base R.family.base
  have hb := hf.family_norm_sub_le_of_size hsimple hj hβ.1 hβ.2 hg hnum hw'
    R.family.isOpen R.family.convex R.family.conj (Q := R.family.coords) R.analytic
    (fun y hy ↦ ((rep y hy).smoothQuint_inLie hG).cast _)
    (fun y hy ↦ (rep y hy).smoothQuint_num hj R.contains hh hs₀.le hβ.1
      (hnum.bounds hg.one_le).2.1)
    (fun y hy hr₀ ν ↦ ⟨by
      suffices ∀ {k : ℕ} (e : C.size = k) (x : Site k) (B : Form1 N C.size)
          (F : SecondEntryForms N C.size), ((smoothQuint R.Y B F).cast e).A ν x ∈ G.lie from
        this C.size_eq_N0 x₀ _ _
      rintro _ rfl _ _ _
      exact G.zero_mem_lie, R.real_log y hy hr₀ ν x₀⟩)
    (q := fun y ↦ (R.family.pair y).finerPair C)
    (fun y hy ↦ (R.along y hy).analyticAt (hE.holomorphicAlong X hX z hz))
    (fun y hy hr₀ ↦ ⟨(R.along y hy).mem.1, R.real_pair y hy hr₀⟩)
    (Site.castGauge_mem C.size_eq_N0 R.family.u)
    (fun y hy _ ↦ ((rep y hy).smoothQuint_pair hG R.contains).1)
    (fun y hy _ ↦ ((rep y hy).smoothQuint_pair hG R.contains).2) R.mem
  obtain ⟨hm, hp'⟩ := (R.along _ R.mem).mem
  have heq := hE.interiorLocalOn X hX z hz _ hm hp' p R.complex (by
    rw [PairOn.fromFinerPair_finerPair (hZ.trans R.contains)]
    exact (PairOn.eqOnInterior_interiorPart _).symm.trans R.agrees)
  dsimp only at heq
  rw [heq]
  simpa only [PairOn.fromFinerPair_one_zero] using hb

end CoreLean.WilsonLoop

end
