module

public import CoreLean.WilsonLoop.Proof.AffineCellIdentity
public import CoreLean.WilsonLoop.Proof.AffineTwoRunsSecond

/-!
# Step frames on the covers of a torus

`StepFrame.CoverFrames` collects the hypotheses on the frames shared by the two families in
Supplement `lem:cell-identity`(iii). The reference numbers are common to the covers, while the
reference length is half the period of each cover ([WL] `lem:infinite-volume`(i)).

* `cellIdentity_infiniteVolume_of_isRegular_of_coverFrames` treats the first family.
* `cellIdentity_infiniteVolume_of_coverFrames` treats the second family under
  `StepFrame.FamiliesAgree` on consecutive covers.

Both statements keep the hypotheses on the families separate, including the coefficient
of [WL] `eq:beta-definition`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

open Filter RetainedSmallField Lattices

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

local notation "T" m => C.onTorus (C.mT + m) (Nat.le_add_right _ _)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The frame hypotheses for Supplement `lem:cell-identity`(iii). We assume common numbers for
the spaces of pairs, a minimal orbit on each cover (Core `thm:minimiser`), and the reference
length of half the period on each cover (expected from [WL] `lem:infinite-volume`(i)). -/
structure StepFrame.CoverFrames (Φ : ∀ m : ℕ, StepFrame (T m) G)
    (P₀ : DerivedConstants G.lieInput_of_compactSpace C.L) (βd Br : ℝ) (mc : ℕ)
    (α₀ α₁ κ : ℝ) : Prop where
  good : P₀.Good
  βd_le : βd ≤ P₀.βb
  hasNumbers : ∀ m, (Φ m).Pd.HasNumbers P₀ βd Br mc
  isMinimalOrbit : ∀ m, (Φ m).c.minimiser.IsMinimalOrbit (Φ m).c.hr (Φ m).c.hG
  α₀_pos : 0 < α₀
  α₁_pos : 0 < α₁
  polarisationKappa_le : polarisationKappa ≤ κ
  ᾱ₀_eq : ∀ m, (Φ m).c.ᾱ₀ = α₀
  ᾱ₁_eq : ∀ m, (Φ m).c.ᾱ₁ = α₁
  κ_eq : ∀ m, (Φ m).c.κ = κ
  ref_eq : ∀ m, (Φ m).ref = (Φ 0).ref
  inv_M_le : (C.M : ℝ)⁻¹ ≤ (Φ 0).ref.δ₆
  refLength_eq : ∀ m, (Φ m).ℓr = ellT C.L (C.mT + m) / 2

/-- Build the frame hypotheses of Supplement `lem:cell-identity`(iii) from the conjunction of
equalities used in `cellIdentity_infiniteVolume` and the other frame assumptions. -/
theorem StepFrame.CoverFrames.mk' {Φ : ∀ m : ℕ, StepFrame (T m) G}
    {P₀ : DerivedConstants G.lieInput_of_compactSpace C.L} {βd Br : ℝ} {mc : ℕ} {α₀ α₁ κ : ℝ}
    (hP₀ : P₀.Good) (hd : βd ≤ P₀.βb) (hP : ∀ m, (Φ m).Pd.HasNumbers P₀ βd Br mc)
    (hmin : ∀ m, (Φ m).c.minimiser.IsMinimalOrbit (Φ m).c.hr (Φ m).c.hG)
    (ha : 0 < α₀) (ha' : 0 < α₁) (hκ : polarisationKappa ≤ κ)
    (hn : ∀ m, (Φ m).c.ᾱ₀ = α₀ ∧ (Φ m).c.ᾱ₁ = α₁ ∧ (Φ m).c.κ = κ ∧
      (Φ m).ref = (Φ 0).ref) (hδ : (C.M : ℝ)⁻¹ ≤ (Φ 0).ref.δ₆)
    (href : ∀ m, (Φ m).ℓr = ellT C.L (C.mT + m) / 2) :
    StepFrame.CoverFrames Φ P₀ βd Br mc α₀ α₁ κ where
  good := hP₀
  βd_le := hd
  hasNumbers := hP
  isMinimalOrbit := hmin
  α₀_pos := ha
  α₁_pos := ha'
  polarisationKappa_le := hκ
  ᾱ₀_eq m := (hn m).1
  ᾱ₁_eq m := (hn m).2.1
  κ_eq m := (hn m).2.2.1
  ref_eq m := (hn m).2.2.2
  inv_M_le := hδ
  refLength_eq := href

/-- The common constants in the form used by the two proofs of Supplement
`lem:cell-identity`(iii). -/
theorem StepFrame.CoverFrames.constants_eq {Φ : ∀ m : ℕ, StepFrame (T m) G}
    {P₀ : DerivedConstants G.lieInput_of_compactSpace C.L} {βd Br : ℝ} {mc : ℕ} {α₀ α₁ κ : ℝ}
    (hΦ : StepFrame.CoverFrames Φ P₀ βd Br mc α₀ α₁ κ) (m : ℕ) :
    (Φ m).c.ᾱ₀ = α₀ ∧ (Φ m).c.ᾱ₁ = α₁ ∧ (Φ m).c.κ = κ ∧ (Φ m).ref = (Φ 0).ref :=
  ⟨hΦ.ᾱ₀_eq m, hΦ.ᾱ₁_eq m, hΦ.κ_eq m, hΦ.ref_eq m⟩

variable [ConnectedSpace G.carrier]

/-- Supplement `lem:cell-identity`(iii) for the first family, with the action evaluated by (ii).
Under the common frame hypotheses, the stable affine cell terms sum to `β` times the action
Hessian. We assume regularity and covariance (Core `def:regular-terms`), agreement on small
domains (expected from [WL] `lem:infinite-volume`(ii)) and the reference coefficient on every
cover (expected from [WL] `eq:beta-definition` and `lem:infinite-volume`(i)). -/
theorem cellIdentity_infiniteVolume_of_isRegular_of_coverFrames {Φ : ∀ m : ℕ, StepFrame (T m) G}
    {P₀ : DerivedConstants G.lieInput_of_compactSpace C.L} {βd Br : ℝ} {mc : ℕ} {α₀ α₁ κ : ℝ}
    (hΦ : StepFrame.CoverFrames Φ P₀ βd Br mc α₀ α₁ κ)
    (hsimple : G.IsSimple) (hL : 49 ≤ C.L)
    {j : ℕ} (hj : j + 1 ≤ C.k)
    (E : ∀ m : ℕ, ∀ i : ℕ, ∀ hi : i ≤ C.k, RegularFamily N ((T m).pi i hi) ((T m).cells i hi))
    {E₀ β : ℝ}
    (hr : ∀ m, (E m (j + 1) hj).IsRegular G (fun X ↦ pairSpace (Φ m).Pd (j + 1)
      (((T m).pi (j + 1) hj).unionSites X) α₀ α₁ α₀) E₀ κ)
    (hcov : ∀ m, (Φ m).c.IsCovariantFamily hj (E m (j + 1) hj))
    (hag : ∀ m, Cover.AgreeOnSmallDomains (S := (Φ m).D₀.toSeqDom)
      (S' := (Φ (m + 1)).D₀.toSeqDom) (d := 1) ⟨rfl, rfl, rfl, rfl⟩
      (Φ m).Q₀ (Φ (m + 1)).Q₀ (j + 1) α₀ α₁
      (regularTermFamily (Φ m).D₀ (E m) (j + 1))
      (regularTermFamily (Φ (m + 1)).D₀ (E (m + 1)) (j + 1)))
    (hc : ∀ m, (Φ m).IsCoefficient (E m) E₀ β (j + 1) hj)
    (b o : Fin 4 → ℤ) (ho : ∀ m, (fun μ ↦ ↑(o μ)) ∈ ((T m).pi (j + 1) hj).sites
      (fun μ ↦ b μ)) (F F' : Fin 4 → Fin 4 → Mat)
    (hF : ∀ μ ν, F μ ν ∈ G.lieC) (hF' : ∀ μ ν, F' μ ν ∈ G.lieC)
    (hs : ∀ μ ν, F ν μ = -F μ ν) (hs' : ∀ μ ν, F' ν μ = -F' μ ν) :
    ∃ H : Finset (Fin 4 → ℤ) → ℂ,
      (∀ X, ∀ᶠ m in atTop, (E m (j + 1) hj).affineCellTerm (Φ m).c.hG
        (C.spacing 0) b o F F' X = H X) ∧
      HasSum H ((β : ℂ) * ((C.M : ℂ) ^ 4 * (C.spacing (j + 1) : ℂ) ^ 4 *
        ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then ntr (F μ ν * F' μ ν) else 0)) :=
  cellIdentity_infiniteVolume hsimple hL hj Φ E hΦ.good hΦ.βd_le hΦ.hasNumbers
    hΦ.isMinimalOrbit hΦ.α₀_pos hΦ.α₁_pos hΦ.polarisationKappa_le hΦ.constants_eq hΦ.inv_M_le
    hr hcov hag hΦ.refLength_eq hc b o ho F F' hF hF' hs hs'

/-- Supplement `lem:cell-identity`(iii) for the second family `(D m).Ec`, with the action evaluated
by (ii). We assume regularity along the open classes and covariance (Core `def:derived-terms`).
Membership of the pairs of size `ρ` over the trivial gauge field is assumed uniformly on the
covers (expected from Supplement `lem:free-field-pairs`). Agreement of consecutive covers is
assumed here (expected from [WL] `lem:infinite-volume`(ii)), as is the reference coefficient
on every cover (expected from [WL] `eq:beta-definition` and `lem:infinite-volume`(i)). -/
theorem cellIdentity_infiniteVolume_of_coverFrames {Φ : ∀ m : ℕ, StepFrame (T m) G}
    {P₀ : DerivedConstants G.lieInput_of_compactSpace C.L} {βd Br : ℝ} {mc : ℕ} {α₀ α₁ κ : ℝ}
    (hΦ : StepFrame.CoverFrames Φ P₀ βd Br mc α₀ α₁ κ)
    (hsimple : G.IsSimple) (hL : 49 ≤ C.L)
    {j : ℕ} (hj : j + 1 ≤ C.k)
    (R : ∀ m : ℕ, ∀ i : ℕ, ∀ hi : i ≤ C.k, RTermFamily N ((T m).pi i hi))
    (D : ∀ m : ℕ, DensityCouplings N (T m)) {n : ℕ} (hjn : j + 1 ≤ n)
    (hag : ∀ m, (Φ m).FamiliesAgree (Φ (m + 1)) n (R m) (R (m + 1)) (D m) (D (m + 1)))
    {E₀ β : ℝ}
    (hr : ∀ m, ((D m).Ec (j + 1) hj).IsRegularAlong G
      (torusOver (Φ m).D₀ hj ((Φ m).openOver (R m) (j + 1))) E₀ κ)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hmem : ∀ m, ∀ X ∈ Cubes.domains ((T m).pi (j + 1) hj).num,
      ∀ {v : Form1 N (T m).size × Form1 N (T m).size},
      IsNearSize G (T m).toScales (((T m).pi (j + 1) hj).unionSites X) (j + 1) βd ρ v →
      (nearPair (C.spacing 0 : ℂ) (((T m).pi (j + 1) hj).unionSites X) v.1 v.2, 1) ∈
        torusOver (Φ m).D₀ hj ((Φ m).openOver (R m) (j + 1)) X)
    (hcov : ∀ m, (Φ m).c.IsCovariantFamily hj ((D m).Ec (j + 1) hj))
    (hc : ∀ m, (Φ m).IsCoefficient (D m).Ec E₀ β (j + 1) hj)
    (b o : Fin 4 → ℤ) (ho : ∀ m, (fun μ ↦ ↑(o μ)) ∈ ((T m).pi (j + 1) hj).sites
      (fun μ ↦ b μ)) (F F' : Fin 4 → Fin 4 → Mat)
    (hF : ∀ μ ν, F μ ν ∈ G.lieC) (hF' : ∀ μ ν, F' μ ν ∈ G.lieC)
    (hs : ∀ μ ν, F ν μ = -F μ ν) (hs' : ∀ μ ν, F' ν μ = -F' μ ν) :
    ∃ H : Finset (Fin 4 → ℤ) → ℂ,
      (∀ X, ∀ᶠ m in atTop, ((D m).Ec (j + 1) hj).affineCellTerm (Φ m).c.hG
        (C.spacing 0) b o F F' X = H X) ∧
      HasSum H ((β : ℂ) * ((C.M : ℂ) ^ 4 * (C.spacing (j + 1) : ℂ) ^ 4 *
        ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then ntr (F μ ν * F' μ ν) else 0)) :=
  cellIdentity_infiniteVolume_of_familiesAgree hsimple hL hj Φ R D hjn hag hΦ.good hΦ.βd_le
    hΦ.hasNumbers hΦ.isMinimalOrbit hΦ.α₀_pos hΦ.α₁_pos hΦ.polarisationKappa_le hΦ.constants_eq
    hΦ.inv_M_le hr hρ hmem hcov hΦ.refLength_eq hc b o ho F F' hF hF' hs hs'

end CoreLean.WilsonLoop
