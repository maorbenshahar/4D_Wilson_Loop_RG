module

public import CoreLean.WilsonLoop.Core.InteriorEvaluationPairs
public import CoreLean.WilsonLoop.Core.MembershipChainFactors
public import CoreLean.WilsonLoop.Core.MembershipThroughGeometry
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# The geometric sum of the third links

## Main definitions

`Geometry.MembershipMoves` collects the explicit conditions and the source and excess
bounds of Core `prop:membership-moves` used in the proof of `prop:membership-through`.

## Main statements

`Geometry.nested_sum` proves Core `eq:nested-sum` in a finer unit, for any subset of the
earlier links outside their respective `𝒲₂`. In particular one can start after the last
reset at the site.

## Implementation notes

Use the operation orders for the first sum and the strictly decreasing reading indices
for the second sum. They contribute one and two times the radius respectively. The bounds
on the radii are needed only from the layer at the site up to the largest order.

## References

Core `prop:membership-through`, `eq:nested-layers`, `eq:nested-sum`,
`prop:membership-moves`, `eq:excess-hypothesis`, `eq:excess-profile`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.ThroughFormation.Geometry

variable {N R : ℕ} {G : GaugeGroup N} {C : CubeSystem} {𝔟 : BoundaryParams C G}
  {T : ThroughFormation} (D : T.Geometry 𝔟 R)

/-- The alternatives of Core `prop:membership-moves`(iii) at a site of `X` outside
`𝒲₂`. The profile applies off the components and in the top domain of the term. -/
def ProfileSite (s : Fin (R + 1)) (x : Site C.size) : Prop :=
  x ∉ (D.level s).term.treatedRegion (D.level s).components ∨ x ∈ (D.level s).term.Ω (T.n s)

/-- The conclusions used from Core `prop:membership-moves` for the operation at `s`.
Part (i) is the explicit conditions on each later reading domain including the present
one. Part (ii) concerns all of `Y₃`. Both alternatives of (iii) concern `X ∖ 𝒲₂`.
The optional membership assertion in (i) for formations without a previous chain of
the same order is not needed here. -/
structure MembershipMoves [NeZero N] (s : Fin (R + 1)) (P : PairSpaceParams N C G)
    (ρ : EvaluationRadii) (ν K E : ℝ) (p : PairOn N (D.level s).Y₁)
    (U : GField G C.size) (source nearSource excess : Site C.size → ℝ) : Prop where
  explicit : ∀ r (h : s ≤ r), HasExplicitConditions P (D.level r).label.Ω
    (ρ.chainBounds P.β (T.n s) (D.level r).j) (D.level r).j
    (p.restrict ((D.X_anti h).trans (D.level s).subset)) (SupportField.restrict (D.level r).X U)
  sources : ∀ x ∈ (D.level s).Y₃, source x ≤ K * E
  excess_le : ∀ x ∈ (D.level s).X \ (D.level s).term.chainNbhd (T.P s) (D.level s).components 2,
    ((D.level s).iota x = (D.level s).m D.large x →
      excess x ≤ ν * (2⁻¹ : ℝ) ^ (T.n s - (D.level s).m D.large x) *
        ρ.ρ₀ ((D.level s).m D.large x)) ∧
    ((D.level s).iota x < (D.level s).m D.large x →
      C.spacing ((D.level s).iota x) / C.spacing ((D.level s).o x) * excess x ≤
        ν * ρ.ρ₀ ((D.level s).iota x))
  profile : ∀ x ∈ (D.level s).X \ (D.level s).term.chainNbhd (T.P s) (D.level s).components 2,
    D.ProfileSite s x → C.spacing ((D.level s).o x) = C.spacing ((D.level s).m D.large x) ∧
      nearSource x ≤ ν * (2⁻¹ : ℝ) ^ (T.n s - (D.level s).m D.large x) *
        ρ.ρ₀ ((D.level s).m D.large x)
  drop : ∀ x ∈ (D.level s).X \ (D.level s).term.chainNbhd (T.P s) (D.level s).components 2,
    ¬ D.ProfileSite s x → (D.level s).m D.large x = T.n s ∧ (D.level s).iota x < T.n s

/-- The factor of the units absorbs the growth allowed by `lem:factor-field`(i),
leaving a half per layer in Core `eq:nested-sum`. -/
private theorem radius_decay {u : ℕ → ℝ} {m i : ℕ} (hL : 4 ≤ C.L) (hi : m ≤ i)
    (hu : 0 ≤ u m) (hg : m < i → u i ≤ 3 / 4 * 2 ^ (i - m) * u m) :
    C.spacing m / C.spacing i * u i ≤ (2⁻¹ : ℝ) ^ (i - m) * u m := by
  rcases hi.eq_or_lt with rfl | h
  · simp [(C.spacing_pos _).ne']
  have hL' : (4 : ℝ) ≤ C.L := by exact_mod_cast hL
  have hp : (0 : ℝ) < C.L := by linarith
  rw [C.spacing_div_spacing_eq_inv_pow h.le, inv_mul_le_iff₀ (by positivity), ← mul_assoc,
    ← mul_pow]
  refine (hg h).trans (mul_le_mul_of_nonneg_right ?_ hu)
  exact (mul_le_of_le_one_left (by positivity) (by norm_num)).trans
    (pow_le_pow_left₀ zero_le_two (by linarith) _)

/-- The two geometric sums in `eq:nested-sum` start at `d = 1` and `d = 0`. -/
private theorem sum_distinct {I : Finset (Fin (R + 1))} {v : Fin (R + 1) → ℝ}
    {c : ℝ} (hc : 0 ≤ c) (i : Fin (R + 1) → ℕ) (m d : ℕ)
    (hi : StrictAntiOn i (↑I : Set _)) (hd : ∀ s ∈ I, m + d ≤ i s)
    (hv : ∀ s ∈ I, v s ≤ (2⁻¹ : ℝ) ^ (i s - m) * c) :
    ∑ s ∈ I, v s ≤ (2⁻¹ : ℝ) ^ d / (1 - 2⁻¹) * c := by
  let f := fun s ↦ i s - m
  have hinj : Set.InjOn f (↑I : Set _) := by
    intro s hs t ht he
    have he' : i s = i t := by
      unfold f at he
      have := hd s hs
      have := hd t ht
      omega
    exact hi.injOn hs ht he'
  have hsub : I.image f ⊆ Ico d (I.sup f + 1) := by
    intro k hk
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hk
    exact mem_Ico.2 ⟨Nat.le_sub_of_add_le' (hd s hs), Nat.lt_succ_of_le (le_sup hs)⟩
  refine (sum_le_sum hv).trans ?_
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ hc
  have hsum := sum_le_sum_of_subset_of_nonneg (f := fun k ↦ (2⁻¹ : ℝ) ^ k) hsub
    (fun _ _ _ ↦ by positivity)
  rw [sum_image hinj] at hsum
  exact hsum.trans (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num))

/-- The contribution from a layer `i`, including any decay from an order `n ≥ i`.
In the second case of `eq:excess-hypothesis` take `n = i`. -/
private theorem link_le {u : ℕ → ℝ} {m i n : ℕ} {a b e ν : ℝ} (hL : 4 ≤ C.L)
    (hi : m ≤ i) (hin : i ≤ n) (ha : 0 ≤ a) (ham : a ≤ C.spacing m)
    (hν : 0 ≤ ν) (hu : 0 ≤ u m) (hg : m < i → u i ≤ 3 / 4 * 2 ^ (i - m) * u m)
    (he : C.spacing i / b * e ≤ ν * (2⁻¹ : ℝ) ^ (n - i) * u i) :
    a / b * e ≤ (2⁻¹ : ℝ) ^ (n - m) * (ν * u m) := by
  have hp := C.spacing_pos i
  have h₁ := mul_le_mul_of_nonneg_left he (div_nonneg ha hp.le)
  rw [← mul_assoc, div_mul_div_cancel₀ hp.ne'] at h₁
  have h₂ : a / C.spacing i * u i ≤ (2⁻¹ : ℝ) ^ (i - m) * u m := by
    rcases le_total 0 (u i) with h | h
    · exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ham hp.le) h).trans
        (radius_decay hL hi hu hg)
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans (by positivity)
  refine h₁.trans ?_
  rw [show n - m = n - i + (i - m) by omega, pow_add]
  linarith only [mul_le_mul_of_nonneg_left h₂
    (show 0 ≤ ν * (2⁻¹ : ℝ) ^ (n - i) by positivity)]

variable [NeZero N] {P : PairSpaceParams N C G} {ρ : EvaluationRadii}
  {ν K : ℝ} {E : Fin (R + 1) → ℝ} {p : ∀ s, PairOn N (D.level s).Y₁}
  {U : Fin (R + 1) → GField G C.size}
  {source nearSource excess : Fin (R + 1) → Site C.size → ℝ}

/-- **The sum of the link constants** (Core `eq:nested-sum`), divided by the common
factor `C_κ`. The estimate is local to `x`. A level is counted only if the site lies
outside its `𝒲₂`. The two classes here refer to the excess profile at that site,
independently of which levels have a reset elsewhere. -/
theorem nested_sum (hn : StrictAnti fun s : Fin (R + 1) ↦ T.n s)
    {r : Fin (R + 1)} {x : Site C.size} (hx : x ∈ (D.level r).Y)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ C.spacing ((D.level r).m D.large x))
    (hν : 0 ≤ ν) (hρ : ∀ i j, i < j → j ≤ C.k → ρ.ρ₀ j ≤ 3 / 4 * 2 ^ (j - i) * ρ.ρ₀ i)
    (hmono : ρ.ρ₀ ((D.level r).m D.large x) ≤ ρ.ρ₀ (T.n r))
    (I : Finset (Fin (R + 1))) (hI : ∀ s ∈ I, s < r)
    (hout : ∀ s ∈ I, x ∉ (D.level s).term.chainNbhd (T.P s) (D.level s).components 2)
    (hmoves : ∀ s ∈ I, D.MembershipMoves s P ρ ν K (E s) (p s) (U s)
      (source s) (nearSource s) (excess s))
    (he : ∀ s ∈ I, excess s x ≤ nearSource s x) :
    ∑ s ∈ I, a / C.spacing ((D.level s).o x) * excess s x ≤ 3 * ν * ρ.ρ₀ (T.n r) := by
  classical
  let m := (D.level r).m D.large x
  let v := fun s ↦ a / C.spacing ((D.level s).o x) * excess s x
  let i := fun s ↦ (D.level s).iota x
  let A := fun s ↦ D.ProfileSite s x
  have hmem (s) (hs : s ∈ I) :
      x ∈ (D.level s).X \ (D.level s).term.chainNbhd (T.P s) (D.level s).components 2 :=
    mem_sdiff.2 ⟨D.Y_subset_X (hI s hs) hx, hout s hs⟩
  have hm (s) (hs : s ∈ I) : m ≤ i s := (D.nested_layers (hI s hs) hx).2.1
  have hL : 4 ≤ C.L := by have := D.large; omega
  have hpos := (ρ.ρ₀_pos m).le
  have hc := mul_nonneg hν hpos
  have h₁ : ∑ s ∈ I.filter A, v s ≤ (2⁻¹ : ℝ) ^ 1 / (1 - 2⁻¹) * (ν * ρ.ρ₀ m) := by
    refine sum_distinct hc (fun s ↦ T.n s) m 1 (hn.strictAntiOn _) (fun s hs ↦
      ((D.level r).m_le D.large x).trans_lt (hn (hI s (mem_filter.1 hs).1))) ?_
    intro s hs
    obtain ⟨hs, hA⟩ := mem_filter.1 hs
    obtain ⟨hu, hb⟩ := (hmoves s hs).profile x (hmem s hs) hA
    have hi := (D.m_le_o (hI s hs) hx).trans ((D.level s).o_le_m D.large x)
    have hj := (D.level s).m_le D.large x
    refine link_le hL hi hj ha ha' hν hpos
      (fun h ↦ hρ _ _ h (hj.trans (D.level s).term.ord_le)) ?_
    rw [hu, div_self (C.spacing_pos _).ne', one_mul]
    exact (he s hs).trans hb
  have drop (s) (hs : s ∈ I.filter fun t ↦ ¬ A t) :
      (D.level s).m D.large x = T.n s ∧ i s < T.n s :=
    (hmoves s (mem_filter.1 hs).1).drop x (hmem s (mem_filter.1 hs).1) (mem_filter.1 hs).2
  have h₂ : ∑ s ∈ I.filter (fun s ↦ ¬ A s), v s ≤
      (2⁻¹ : ℝ) ^ 0 / (1 - 2⁻¹) * (ν * ρ.ρ₀ m) := by
    refine sum_distinct hc i m 0 ?_ (fun s hs ↦ hm s (mem_filter.1 hs).1) ?_
    · intro s hs t ht hst
      have hxt := (D.level t).Y₃_subset ((D.level t).X_subset_Y₃
        (D.Y_subset_X (hI t (mem_filter.1 ht).1) hx))
      exact ((drop t ht).2.trans_eq (drop t ht).1.symm).trans_le
        (D.nested_layers hst hxt).2.1
    intro s hs
    obtain ⟨hm', hi⟩ := drop s hs
    have hs' := (mem_filter.1 hs).1
    refine link_le hL (hm s hs') le_rfl ha ha' hν hpos
      (fun h ↦ hρ _ _ h (hi.le.trans (D.level s).term.ord_le)) ?_
    rw [tsub_self, pow_zero, mul_one]
    exact ((hmoves s hs').excess_le x (hmem s hs')).2 (hi.trans_eq hm'.symm)
  rw [← sum_filter_add_sum_filter_not I A]
  refine (add_le_add h₁ h₂).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hmono hν]

end CoreLean.WilsonLoop.ThroughFormation.Geometry
