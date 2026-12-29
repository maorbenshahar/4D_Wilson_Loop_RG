module

public import CoreLean.WilsonLoop.Core.ComponentIntegralComplexAttached

/-!
# Relic readings of the old region — Core `prop:component-integral-complex`(ii)

`relicSupOn` takes the supremum in `def:component-factor` over the fields
of the component with fixed ancestor fields. `ReadsRelic` specifies the two
values on a single family of the density. The centre gives a finite lower
bound and the oscillation estimate a finite upper bound.

The sum is over the entire attached relic list. Dropping an unread relic
from the sum of suprema would require a sign condition. The comparison
with the ancestor's `relicFactor` uses `KeepsRelicTerms`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped ENNReal Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.DensityTerm.ComponentForm

open Label.LeftBehindValues

variable {C : CubeSystem} {N n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]
  {t : CoreTerm C G n} {f : t.ComponentForm} {X : t.label.largeComponents}
  {S : DensitySpaces N C} {Φ : Type*} {π : f.Φ X → Φ} {φ : Φ}
  {r : ℕ × Finset (Site C.size)} {hr : r ∈ t.label.relics} {z z₀ : ℂ}

/-- Core `def:component-factor` at order `n` with only the fields of the
ancestor fixed. As for `relicSup`, all label fields on this fibre are allowed. -/
def relicSupOn (f : t.ComponentForm) (S : DensitySpaces N C) (X : t.label.largeComponents)
    (π : f.Φ X → Φ) (φ : Φ) (r : ℕ × Finset (Site C.size)) (hr : r ∈ t.label.relics) :
    EReal :=
  ⨆ (y : f.Φ X) (_ : π y = φ), f.relicSup S X r hr y

/-- For the component itself this is the defining number of `def:component-factor`. -/
@[simp] theorem relicSupOn_id (φ : f.Φ X) :
    f.relicSupOn S X id φ r hr = f.relicSup S X r hr φ := by
  simp [relicSupOn]

/-- The old chain readings of one relic of `prop:lumped-real` and
`prop:component-integral-complex`(ii). The family test applies on the
intersection with the label support, as in `def:density`. The values at
the two arguments use one field, including the same pending variables. -/
def ReadsRelic (f : t.ComponentForm) (S : DensitySpaces N C) (X : t.label.largeComponents)
    (π : f.Φ X → Φ) (φ : Φ) (r : ℕ × Finset (Site C.size)) (hr : r ∈ t.label.relics)
    (z z₀ : ℂ) : Prop :=
  let R := t.relicTerm r hr
  ∃ x : t.Field, π ((f.split x).2 X) = φ ∧
    ∃ ψ ∈ S.relicFamiliesIn r.1 t.label.support (R.term.support {R.cube}),
      IsReadFamily G (R.term.domain {R.cube} (t.fluct x) (t.pending x)) (t.fluct x) ψ ∧
      (∃ s ∈ ψ.domain, z = R.term {R.cube} (ψ.toFun s).1 (t.fluct x) (t.pending x)
        (ψ.toFun s).2.1 (ψ.toFun s).2.2) ∧
      z₀ = R.term {R.cube} (ψ.toFun ψ.centre).1 (t.fluct x) (t.pending x)
        (ψ.toFun ψ.centre).2.1 (ψ.toFun ψ.centre).2.2

/-- The real point gives an argument in `def:component-factor`, so the
supremum on this fibre is not the supremum of the empty set. -/
theorem ReadsRelic.centre_le (h : f.ReadsRelic S X π φ r hr z z₀) :
    (z₀.re : EReal) ≤ f.relicSupOn S X π φ r hr := by
  obtain ⟨x, hx, ψ, -, hψ, -, rfl⟩ := h
  have hm := hψ.mapsTo hψ.centre_mem
  rw [hψ.rotation_eq _ hψ.centre_mem]
  refine le_iSup₂_of_le ((f.split x).2 X) hx
    (le_relicSup (f := f) hr x ?_ hψ.isRealArg)
  rw [← hψ.rotation_eq _ hψ.centre_mem]
  exact hm

variable [NeZero N] {d : DensityConstants C G} {D : DensityCouplings N C}

/-- The reading family in `prop:component-integral-complex` is admitted in the
supremum of `def:component-factor`. Its oscillation bound controls the entire
fibre uniformly over the fields outside the ancestor. -/
theorem ReadsRelic.isRelicReading (h : f.ReadsRelic S X π φ r hr z z₀)
    (ht : t.IsDensityTerm d D S) (hB : 0 ≤ d.B₀ * S.relicNumber r) :
    IsRelicReading t S (.relic r (t.label.relic_scale_le_k hr)) z z₀
      (f.relicSupOn S X π φ r hr).toReal := by
  obtain ⟨x, hx, ψ, hm, hψ, ⟨s, hs, rfl⟩, rfl⟩ := h
  rw [hψ.rotation_eq s hs, hψ.rotation_eq _ hψ.centre_mem]
  refine ⟨r, hr, rfl, t.fluct x, t.pending x, ψ, hm, hψ, ⟨s, hs, rfl⟩, rfl, ?_⟩
  refine le_trans ?_ (EReal.le_coe_toReal ?_)
  · exact le_iSup₂_of_le ((f.split x).2 X) hx (le_iSup₂_of_le x rfl le_rfl)
  obtain ⟨M, hM⟩ := (ht.relic r hr).choose_spec.1.exists_relicReadSup_le hB
  have hle : f.relicSupOn S X π φ r hr ≤ (M + d.B₀ * S.relicNumber r : ℝ) :=
    iSup₂_le fun _ _ ↦ iSup₂_le fun _ _ ↦ hM _ _
  exact (hle.trans_lt (EReal.coe_lt_top _)).ne

/-- The family of triples in `def:component-factor` induced by the arguments
of (K2). The rotation is fixed to one throughout the polydisc. -/
def relicFamily (t : CoreTerm C G n) (r : ℕ × Finset (Site C.size)) (hr : r ∈ t.label.relics)
    (A : PolydiscFamily (TermArgument N C.size t.Pending)) :=
  A.map fun a ↦ (a.pairOn ((t.relicTerm r hr).term.support {(t.relicTerm r hr).cube}),
    (1 : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ), fun i : Fin r.1 ↦ a.boundary (i + 1))

/-- Identify the values of the old action with the reading family of
`def:component-factor`. It suffices to check the density's family class on
the intersection with the label support and holomorphy of the pair and
boundary fields separately. No assumption on the value of the relic is used. -/
theorem readsRelic_of_arguments (x : t.Field)
    (A : PolydiscFamily (TermArgument N C.size t.Pending)) (hx : π ((f.split x).2 X) = φ)
    (hc : A.centre ∈ A.domain) (hi : ∀ i, (A.centre i).im = 0)
    (hA : ∀ s ∈ A.domain, (A.toFun s).fields = t.fluct x ∧
      (A.toFun s).pending = t.pending x ∧ (A.toFun s).rotation = 1)
    (hd : ∀ s ∈ A.domain, t.action.IsTermDefinedAt t.label (S.regularPairs d) S.derived
      (.relic r (t.label.relic_scale_le_k hr)) (A.toFun s))
    (hmem : (relicFamily t r hr A).map (Prod.map (PairOn.restrict
      (inter_subset_left (s₂ := t.label.support))) id) ∈
        S.relicFamilies r.1 ((t.relicTerm r hr).term.support {(t.relicTerm r hr).cube} ∩
          t.label.support))
    (hq : A.IsHolomorphic fun a ↦
      (a.pairOn ((t.relicTerm r hr).term.support {(t.relicTerm r hr).cube})).toAmbient)
    (hb : A.IsHolomorphic fun a ↦ fun i : Fin r.1 ↦ a.boundary (i + 1))
    (hreal : BoundaryFamily.IsRealArg G ((A.toFun A.centre).pairOn
      ((t.relicTerm r hr).term.support {(t.relicTerm r hr).cube})) (t.fluct x) 1
      (fun i : Fin r.1 ↦ (A.toFun A.centre).boundary (i + 1)))
    (D : DensityCouplings N C) {s} (hs : s ∈ A.domain) :
    f.ReadsRelic S X π φ r hr
      (t.action.termAt D t.label (C.spacing 0) d.hG
        (.relic r (t.label.relic_scale_le_k hr)) (A.toFun s))
      (t.action.termAt D t.label (C.spacing 0) d.hG
        (.relic r (t.label.relic_scale_le_k hr)) (A.toFun A.centre)) := by
  refine ⟨x, hx, relicFamily t r hr A, S.mem_relicFamiliesIn.mpr hmem,
    ⟨?_, ?_, fun _ _ ↦ rfl, hc, hi, hreal⟩, ⟨s, hs, ?_⟩, ?_⟩
  · have hu : DifferentiableOn ℂ (fun _ ↦ fun _ : Site C.size ↦
        (1 : Matrix (Fin N) (Fin N) ℂ)) A.domain := differentiableOn_const _
    exact DifferentiableOn.prodMk hq (hu.prodMk hb)
  · intro u hu
    have h := hd u hu
    rw [TermAction.IsTermDefinedAt, (hA u hu).1, (hA u hu).2.1, (hA u hu).2.2] at h
    exact h
  · rw [TermAction.termAt, (hA s hs).1, (hA s hs).2.1, (hA s hs).2.2]
    rfl
  · rw [TermAction.termAt, (hA _ hc).1, (hA _ hc).2.1, (hA _ hc).2.2]
    rfl

open Classical in
/-- The entire old list of relics of `Z` in `prop:lumped-real`. Index it by
the ancestor to count each summand exactly once, even for negative suprema. -/
def attachedRelicIndices {h : ℕ} {u : CoreTerm C G h} (Z : u.label.largeComponents) :
    Finset (TermIndex C) :=
  (relicsIn Z).attach.image fun r ↦ .relic r.val (u.label.relic_scale_le_k
    (mem_filter.mp r.property).1)

open Classical in
/-- The individual real allowance of `prop:lumped-real` at fixed ancestor fields.
Its use below is on fibres with a reading, where the supremum is finite. -/
def relicAllowance (f : t.ComponentForm) (S : DensitySpaces N C) (X : t.label.largeComponents)
    (π : f.Φ X → Φ) (φ : Φ) : TermIndex C → ℝ
  | .relic r _ => if hr : r ∈ t.label.relics then (f.relicSupOn S X π φ r hr).toReal else 0
  | _ => 0

variable {h : ℕ} {u : CoreTerm C G h} {g : u.ComponentForm} {Z : u.label.largeComponents}
  {p : f.Φ X → g.Φ Z} {y : g.Φ Z} {v v₀ : TermIndex C → ℂ}

/-- Core `prop:component-integral-complex`(ii), the relic sum for the two
attached lists, and the comparison of its exponential with the ancestor's
factor used in `lem:old-region-factor`. -/
theorem KeepsRelicTerms.attached_relic_bounds (hk : KeepsRelicTerms g f Z X p)
    (ht : t.IsDensityTerm d D S) (hB : ∀ r ∈ relicsIn Z, 0 ≤ d.B₀ * S.relicNumber r)
    (hv : ∀ r (hr : r ∈ relicsIn Z),
      f.ReadsRelic S X p y r (mem_filter.mp (hk.mem_relicsIn r hr)).1
        (v (.relic r (u.label.relic_scale_le_k (mem_filter.mp hr).1)))
        (v₀ (.relic r (u.label.relic_scale_le_k (mem_filter.mp hr).1)))) :
    (∀ i ∈ attachedRelicIndices Z,
      IsRelicReading t S i (v i) (v₀ i) (f.relicAllowance S X p y i)) ∧
    (∑ i ∈ attachedRelicIndices Z, v i).re ≤
      ∑ i ∈ attachedRelicIndices Z, f.relicAllowance S X p y i ∧
    ENNReal.ofReal (Real.exp (∑ i ∈ attachedRelicIndices Z, f.relicAllowance S X p y i)) ≤
      g.relicFactor S Z y := by
  classical
  have H : ∀ i ∈ attachedRelicIndices Z,
      IsRelicReading t S i (v i) (v₀ i) (f.relicAllowance S X p y i) := by
    intro i hi
    obtain ⟨r, -, rfl⟩ := mem_image.mp hi
    rw [relicAllowance, dite_eq_left (mem_filter.mp (hk.mem_relicsIn r.val r.property)).1]
    exact (hv r.val r.property).isRelicReading ht (hB r.val r.property)
  refine ⟨H, ?_, ?_⟩
  · rw [Complex.re_sum]
    exact sum_le_sum fun i hi ↦ (H i hi).re_le
  rw [attachedRelicIndices, sum_image, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg
    (fun _ _ ↦ (Real.exp_pos _).le), relicFactor]
  · refine prod_le_prod fun r _ ↦ ?_
    have hr := (mem_filter.mp (hk.mem_relicsIn r.val r.property)).1
    rw [relicAllowance, dite_eq_left hr, ← EReal.exp_coe]
    apply EReal.exp_monotone
    refine (EReal.coe_toReal_le ?_).trans ?_
    · exact ((EReal.bot_lt_coe _).trans_le (hv r.val r.property).centre_le).ne'
    exact iSup₂_le fun a ha ↦ (hk.relicSup_le S r.property a).trans_eq (by rw [ha])
  · intro a _ b _ hab
    apply Subtype.ext
    exact TermIndex.relic.inj hab

end CoreLean.WilsonLoop.DensityTerm.ComponentForm
