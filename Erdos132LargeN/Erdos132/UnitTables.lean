import Erdos132.Height

namespace Erdos132
open Finset
open scoped Pointwise ComplexConjugate
noncomputable section
open Classical

/-- Two copies of the generators suffice for every monomial image of two phases. -/
theorem cover_pair {G : Type*} [CommGroup G] (f : Circle × Circle →* G)
    (U : Finset Circle) :
    ∃ V : Finset G, V.card ≤ 2*U.card ∧ ∀ z w : Circle, inHull U z → inHull U w →
      finiteRankCover V (f (z,w)) := by
  let l : Circle →* G := f.comp (MonoidHom.inl Circle Circle)
  let r : Circle →* G := f.comp (MonoidHom.inr Circle Circle)
  let V := U.image l ∪ U.image r
  have lift (g : Circle →* G) (hg : U.image g ⊆ V) {x : Circle} (hx : inHull U x) :
      g x ∈ roots (Subgroup.closure (V:Set G)) := by
    obtain ⟨j,hj,hx⟩ := hx
    have sub : Subgroup.closure (U:Set Circle) ≤ (Subgroup.closure (V:Set G)).comap g :=
      (Subgroup.closure_le _).mpr (fun y hy => Subgroup.subset_closure (hg (mem_image_of_mem g hy)))
    exact ⟨j,hj,by rw [←map_pow]; exact sub hx⟩
  refine ⟨V,?_,?_⟩
  · have a := card_union_le (U.image l) (U.image r)
    have b := card_image_le (s:=U) (f:=l)
    have c := card_image_le (s:=U) (f:=r)
    dsimp only [V]; omega
  · intro z w hz hw
    have hl := lift l subset_union_left hz
    have hr := lift r subset_union_right hw
    have e : l z*r w=f (z,w) := by
      change f (z,1)*f (1,w)=_
      rw [←map_mul]; simp
    rw [←e]
    exact (roots (Subgroup.closure (V:Set G))).mul_mem hl hr

def unitBound (O : Outside) (q r : ℕ) (hq : 0<q) := (O.units q r hq).choose

private theorem scale_sum {q : ℕ} (c : Fin q → ℂˣ) (f : Fin q → ℂˣ)
    (den : ℂ) (v : Fin q → ℂ) (term : ∀ i, (c i:ℂ)*(f i:ℂ)*den=v i) (I : Finset (Fin q)) :
    (∑ i ∈ I, (c i:ℂ)*(f i:ℂ))*den=∑ i ∈ I, v i := by
  rw [sum_mul]
  exact sum_congr rfl (fun i _ => term i)

/-- Apply the published unit-equation theorem to the image of a finite
set of labels. The denominator may depend on the label, as happens when
there is no constant monomial. -/
theorem bound_tuples (O : Outside) {q r : ℕ} (hq : 0<q) (U : Finset Circle)
    (rank : 2*U.card ≤ r) (T : Finset ℝ) (z w : ℝ → Circle)
    (hulls : ∀ t ∈ T, inHull U (z t) ∧ inHull U (w t))
    (φ : Circle × Circle →* (Fin q → ℂˣ)) (c : Fin q → ℂˣ)
    (den : ℝ → ℂ) (v : ℝ → Fin q → ℂ)
    (nz : ∀ t ∈ T, den t≠0)
    (terms : ∀ t ∈ T, ∀ i, (c i:ℂ)*(φ (z t,w t) i:ℂ)*den t=v t i)
    (total : ∀ t ∈ T, ∑ i, v t i=den t)
    (proper : ∀ t ∈ T, ∀ I : Finset (Fin q), I.Nonempty → (∑ i ∈ I, v t i)≠0) :
    (T.image (fun t => φ (z t,w t))).card ≤ unitBound O q r hq := by
  obtain ⟨V,card,gen⟩ := cover_pair φ U
  apply (O.units q r hq).choose_spec c V _ (card.trans rank)
  intro x hx
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
  refine ⟨gen _ _ (hulls t ht).1 (hulls t ht).2,?_,?_⟩
  · apply mul_right_cancel₀ (nz t ht)
    rw [scale_sum _ _ _ _ (terms t ht) univ,one_mul,total t ht]
  · intro I hi he
    apply proper t ht I hi
    rw [←scale_sum _ _ _ _ (terms t ht) I,he,zero_mul]

def phases4 : Circle × Circle →* (Fin 4 → ℂˣ) where
  toFun p := ![Circle.toUnits p.1,Circle.toUnits p.1⁻¹,Circle.toUnits p.2,Circle.toUnits p.2⁻¹]
  map_one' := by ext i; fin_cases i <;> simp
  map_mul' a b := by ext i; fin_cases i <;> simp [mul_comm]

def phases3 : Circle × Circle →* (Fin 3 → ℂˣ) where
  toFun p := ![Circle.toUnits (p.1*p.2),Circle.toUnits (p.2/p.1),Circle.toUnits (p.2^2)]
  map_one' := by ext i; fin_cases i <;> simp
  map_mul' a b := by ext i; fin_cases i <;> simp [mul_pow,div_eq_mul_inv] <;> ring

/-- Multiplying the variable terms by these fixed coefficients gives
u z, conjugate(u z), v w, conjugate(v w). -/
def terms4 (u v : ℂ) : Fin 4 → ℂ := ![u,conj u,v,conj v]
def terms3 (u v : ℂ) : Fin 3 → ℂ := ![u,conj u,v]

/-- If a subsum of the four terms vanishes, its real part is an integer
combination of Re(u) and Re(v), using each at most twice. Outside the four
listed labels every nonempty combination has nonzero real part. -/
theorem nondeg4 (A B t : ℝ) (u v : ℂ) (t₁ : t=A+2*u.re) (t₂ : t=B-2*v.re)
    (ab : A≠B) (ex : t ∉ ({A,B,2*A-B,2*B-A}:Finset ℝ)) :
    ∀ I : Finset (Fin 4), I.Nonempty → (∑ i ∈ I, terms4 u v i)≠0 := by
  simp only [mem_insert,mem_singleton,not_or] at ex
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ex
  intro I hi he
  have real := congrArg Complex.re he
  fin_cases I <;> norm_num [terms4,Finset.sum_insert] at hi real <;> (exfalso; first
    | apply h₁; linarith only [real,t₁,t₂]
    | apply h₂; linarith only [real,t₁,t₂]
    | apply h₃; linarith only [real,t₁,t₂]
    | apply h₄; linarith only [real,t₁,t₂]
    | apply ab; linarith only [real,t₁,t₂])

/-- With the same constant term the real parts are opposites. A proper
cancellation involving one term of each pair would give equal norms. -/
theorem nondeg3 (u v : ℂ) (op : u.re+v.re=0) (nz : u.re≠0) (different : ‖u‖≠‖v‖) :
    ∀ I : Finset (Fin 3), I.Nonempty → (∑ i ∈ I, terms3 u v i)≠0 := by
  have uv : u+v≠0 := fun h => different (by rw [eq_neg_of_add_eq_zero_left h,norm_neg])
  have cv : conj u+v≠0 := fun h => different (by
    calc ‖u‖ = ‖conj u‖ := (RCLike.norm_conj _).symm
         _ = ‖v‖ := by rw [eq_neg_of_add_eq_zero_left h,norm_neg])
  intro I hi he
  have real := congrArg Complex.re he
  fin_cases I <;> norm_num [terms3] at hi he real <;> first
    | exact uv he
    | exact cv he
    | apply nz; linarith only [op,real]

end
end Erdos132
