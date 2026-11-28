import Erdos132.UnitTables

namespace Erdos132
open Finset
open scoped Pointwise ComplexConjugate
noncomputable section
open Classical

/-- The two possible nondegenerate unit equations have four and three variables.
Four extra labels cover all exceptional real-part cancellations. -/
def overlapBound (O : Outside) (v : ℕ) :=
  4 + unitBound O 4 (2*v) (by decide) + 2*unitBound O 3 (2*v) (by decide)

private theorem four_terms (O : Outside) {U : Finset Circle} {r : ℕ} (rank : U.card ≤ r)
    (T : Finset ℝ) (A B : ℝ) (ab : A≠B) (u v : ℂ) (hu : u≠0) (hv : v≠0)
    (z w : ℝ → Circle) (hulls : ∀ t ∈ T, inHull U (z t) ∧ inHull U (w t))
    (left : ∀ t ∈ T, t=A+2*(u*(z t:ℂ)).re) (right : ∀ t ∈ T, t=B-2*(v*(w t:ℂ)).re)
    (ex : ∀ t ∈ T, t ∉ ({A,B,2*A-B,2*B-A}:Finset ℝ)) :
    T.card ≤ unitBound O 4 (2*r) (by decide) := by
  let D : ℂ := (B:ℂ)-(A:ℂ)
  have nz : D≠0 := sub_ne_zero.mpr (by exact_mod_cast ab.symm)
  have coeff (i : Fin 4) : terms4 u v i / D ≠ 0 := by
    apply div_ne_zero _ nz
    fin_cases i <;> simp [terms4,hu,hv]
  let c := fun i => Units.mk0 _ (coeff i)
  let X := fun t => u*(z t:ℂ)
  let Y := fun t => v*(w t:ℂ)
  have terms (t) (i : Fin 4) : (c i:ℂ)*(phases4 (z t,w t) i:ℂ)*D=terms4 (X t) (Y t) i := by
    fin_cases i <;> simp [c,terms4,phases4,X,Y,←Circle.coe_inv_eq_conj] <;> field_simp <;> ring
  have total (t) (ht : t ∈ T) : (∑ i, terms4 (X t) (Y t) i)=D := by
    have hl := left t ht
    have hr := right t ht
    change t=A+2*(X t).re at hl
    change t=B-2*(Y t).re at hr
    apply Complex.ext <;> simp [terms4,Fin.sum_univ_succ,D]; linarith
  have bound := bound_tuples O (by decide : 0<4) U (Nat.mul_le_mul_left 2 rank) T z w hulls
    phases4 c (fun _ => D) (fun t => terms4 (X t) (Y t)) (fun _ _ => nz)
    (fun t _ => terms t) total (fun t ht => nondeg4 A B t _ _ (left t ht) (right t ht) ab (ex t ht))
  have inj : Set.InjOn (fun t => phases4 (z t,w t)) T := by
    intro t ht s hs eq
    have hh := congrArg (fun f : Fin 4 → ℂˣ => (f 0:ℂ)) eq
    change (z t:ℂ)=(z s:ℂ) at hh
    calc t = A+2*(u*(z t:ℂ)).re := left t ht
         _ = s := by rw [hh,←left s hs]
  rwa [card_image_of_injOn inj] at bound

private theorem three_terms (O : Outside) {U : Finset Circle} {r : ℕ} (rank : U.card ≤ r)
    (T : Finset ℝ) (A : ℝ) (u v : ℂ) (hu : u≠0) (hv : v≠0) (diff : ‖u‖≠‖v‖)
    (z w : ℝ → Circle) (hulls : ∀ t ∈ T, inHull U (z t) ∧ inHull U (w t))
    (left : ∀ t ∈ T, t=A+2*(u*(z t:ℂ)).re) (right : ∀ t ∈ T, t=A-2*(v*(w t:ℂ)).re)
    (ex : ∀ t ∈ T,t≠A) : T.card ≤ 2*unitBound O 3 (2*r) (by decide) := by
  let X := fun t => u*(z t:ℂ)
  let Y := fun t => v*(w t:ℂ)
  let D := fun t => -conj (Y t)
  have nz (t) : D t≠0 := by simp [D,Y,hv]
  have coeff (i : Fin 3) : terms3 u v i / (-conj v) ≠ 0 := by
    apply div_ne_zero _ (by simp [hv])
    fin_cases i <;> simp [terms3,hu,hv]
  let c := fun i => Units.mk0 _ (coeff i)
  have terms (t) (i : Fin 3) : (c i:ℂ)*(phases3 (z t,w t) i:ℂ)*D t=terms3 (X t) (Y t) i := by
    have hcv : conj v≠0 := by simpa using hv
    fin_cases i <;> simp [c,terms3,phases3,X,Y,D,←Circle.coe_inv_eq_conj,pow_two] <;>
      field_simp [hcv,(w t).coe_ne_zero,(z t).coe_ne_zero] <;> ring
  have op (t) (ht : t∈T) : (X t).re+(Y t).re=0 := by
    have hl := left t ht; have hr := right t ht
    change t=A+2*(X t).re at hl
    change t=A-2*(Y t).re at hr
    linarith
  have total (t) (ht : t∈T) : (∑ i, terms3 (X t) (Y t) i)=D t := by
    have := op t ht
    apply Complex.ext <;> simp [terms3,Fin.sum_univ_succ,D]; linarith
  have nd (t) (ht : t∈T) := nondeg3 (X t) (Y t) (op t ht) (by
    intro hz
    exact ex t ht (by simpa [show (u*(z t:ℂ)).re=0 from hz] using left t ht))
    (by simpa [X,Y] using diff)
  let F := fun t => phases3 (z t,w t)
  have bound := bound_tuples O (by decide : 0<3) U (Nat.mul_le_mul_left 2 rank) T z w hulls
    phases3 c D (fun t => terms3 (X t) (Y t)) (fun t _ => nz t) (fun t _ => terms t) total nd
  let tag := fun t => (F t,decide (0≤(Y t).re))
  have inj : Set.InjOn tag T := by
    intro t ht s hs he
    have eq := congrArg (fun p : (Fin 3 → ℂˣ) × Bool => (p.1 2 : ℂ)) he
    change ((w t)^2 : Circle).val=((w s)^2 : Circle).val at eq
    change (w t:ℂ)^2=(w s:ℂ)^2 at eq
    have sign : decide (0≤(Y t).re)=decide (0≤(Y s).re) := congrArg Prod.snd he
    have same : (Y t).re=(Y s).re := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with eq|eq
      · simp [Y,eq]
      · have neg : (Y t).re= -(Y s).re := by simp [Y,eq]
        have iff : (0≤(Y t).re) ↔ (0≤(Y s).re) := by simpa using sign
        by_cases h : 0≤(Y t).re
        · have := iff.mp h; linarith
        · have := mt iff.mpr h; linarith
    calc t = A-2*(Y t).re := right t ht
         _ = s := by rw [same]; exact (right s hs).symm
  have into : ∀ t ∈ T, tag t ∈ T.image F ×ˢ (univ : Finset Bool) :=
    fun t ht => mem_product.mpr ⟨mem_image_of_mem F ht,mem_univ _⟩
  have card := card_le_card_of_injOn tag into inj
  simp only [card_product,card_univ,Fintype.card_bool] at card
  change (T.image F).card ≤ _ at bound
  omega

/-- Real form of table overlap. Coefficients include the base phase of each coset. -/
theorem real_table_overlap (O : Outside) {U : Finset Circle} {r : ℕ} (rank : U.card ≤ r)
    (T : Finset ℝ) (A B : ℝ) (u v : ℂ) (hu : u≠0) (hv : v≠0) (diff : A=B → ‖u‖≠‖v‖)
    (z w : ℝ → Circle) (hulls : ∀ t ∈ T, inHull U (z t) ∧ inHull U (w t))
    (left : ∀ t ∈ T, t=A+2*(u*(z t:ℂ)).re) (right : ∀ t ∈ T, t=B-2*(v*(w t:ℂ)).re) :
    T.card ≤ overlapBound O r := by
  let E : Finset ℝ := {A,B,2*A-B,2*B-A}
  let S := T \ E
  have cE : E.card ≤ 4 := (card_insert_le ..).trans (by have := @card_le_three ℝ _ B (2*A-B) (2*B-A); omega)
  have small := card_le_card_sdiff_add_card (s:=T) (t:=E)
  change T.card ≤ S.card+E.card at small
  have sub : S ⊆ T := sdiff_subset
  dsimp only [overlapBound]
  by_cases h : A=B
  · subst B
    have cap := three_terms O rank S A u v hu hv (diff rfl) z w (fun t ht => hulls t (sub ht))
      (fun t ht => left t (sub ht)) (fun t ht => right t (sub ht)) (fun t ht he => (mem_sdiff.mp ht).2 (by simp [E,he]))
    omega
  · have cap := four_terms O rank S A B h u v hu hv z w (fun t ht => hulls t (sub ht))
      (fun t ht => left t (sub ht)) (fun t ht => right t (sub ht)) (fun t ht => (mem_sdiff.mp ht).2)
    omega

/-- §4, precisely the overlap field used in §8, with one bound uniform in the
coefficients, the common generators and the two base phases. -/
theorem table_overlap (O : Outside) {U : Finset Circle} {r : ℕ} (rank : U.card≤r)
    (a b c e : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (he : 0<e)
    (diff : (a^2+b^2,a*b)≠(c^2+e^2,c*e)) (v w : Circle) (T : Finset ℝ)
    (common : ∀ t ∈ T, (∃ g, inHull U g ∧ t=table a b (v*g)) ∧
                         (∃ g, inHull U g ∧ t=table c e (w*g))) : T.card ≤ overlapBound O r := by
  choose! z hz left using fun t ht => (common t ht).1
  choose! y hy right using fun t ht => (common t ht).2
  let u : ℂ := -(a*b:ℝ)*(v:ℂ)
  let d : ℂ := (c*e:ℝ)*(w:ℂ)
  have pab : 0<a*b := mul_pos ha hb
  have pce : 0<c*e := mul_pos hc he
  apply real_table_overlap O rank T (a^2+b^2) (c^2+e^2) u d (by simp [u,ha.ne',hb.ne'])
    (by simp [d,hc.ne',he.ne']) (by
      intro eq norm
      have prod : a*b=c*e := by
        simpa [u,d,abs_of_pos ha,abs_of_pos hb,abs_of_pos hc,abs_of_pos he] using norm
      exact diff (Prod.ext eq prod)) z y (fun t ht => ⟨hz t ht,hy t ht⟩)
  · intro t ht
    apply (left t ht).trans
    simp [table,u,Complex.mul_re,Complex.mul_im]; ring
  · intro t ht
    apply (right t ht).trans
    simp [table,d,Complex.mul_re,Complex.mul_im]; ring

end
end Erdos132
