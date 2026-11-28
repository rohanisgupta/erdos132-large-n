import Erdos132.Foundation
import Mathlib.LinearAlgebra.Projection
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

namespace Erdos132
open Finset
open scoped Pointwise
noncomputable section
open Classical

/-- Taking roots of subgroup elements in an abelian group forms a subgroup. -/
def roots {G : Type*} [CommGroup G] (H : Subgroup G) : Subgroup G where
  carrier := {g | ∃ j : ℕ, 0<j ∧ g^j ∈ H}
  one_mem' := ⟨1,by decide,by rw [one_pow]; exact H.one_mem⟩
  mul_mem' := by
    rintro a b ⟨j,hj,ha⟩ ⟨k,hk,hb⟩
    refine ⟨j*k,Nat.mul_pos hj hk,?_⟩
    rw [mul_pow]
    exact H.mul_mem (by rw [pow_mul]; exact H.pow_mem ha k)
      (by rw [Nat.mul_comm j k,pow_mul]; exact H.pow_mem hb j)
  inv_mem' := by
    rintro a ⟨j,hj,ha⟩
    exact ⟨j,hj,by simpa using H.inv_mem ha⟩

theorem le_roots {G : Type*} [CommGroup G] (H : Subgroup G) : H ≤ roots H :=
  fun x hx => ⟨1,by decide,by simpa using hx⟩

theorem roots_le_roots {G : Type*} [CommGroup G] {H K : Subgroup G} (h : H ≤ roots K) :
    roots H ≤ roots K := by
  rintro x ⟨j,hj,hx⟩
  obtain ⟨k,hk,hh⟩ := h hx
  exact ⟨j*k,Nat.mul_pos hj hk,by rwa [pow_mul]⟩

/-- A real additive height on phases whose kernel consists of torsion. Project
the argument along the rational multiples of the period. The complement is
chosen once and its order is used only on finite sets. -/
theorem exists_height : ∃ h : Circle → ℝ, (∀ x y, h (x*y)=h x+h y) ∧
    (∀ x y, h x=h y → ∃ j : ℕ, 0<j ∧ (x/y)^j=1) := by
  let period : ℝ := 2*Real.pi
  let L := Submodule.span ℚ ({period} : Set ℝ)
  obtain ⟨V,hV⟩ := L.exists_isCompl
  let f : ℝ →ₗ[ℚ] ℝ := V.subtype.comp (V.linearProjOfIsCompl L hV.symm)
  have ker (x : ℝ) : f x=0 ↔ x ∈ L := by
    change ((V.linearProjOfIsCompl L hV.symm x : V) : ℝ)=0 ↔ _
    exact (show ((V.linearProjOfIsCompl L hV.symm x : V) : ℝ)=0 ↔
      V.linearProjOfIsCompl L hV.symm x=0 from ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩).trans
      (Submodule.linearProjOfIsCompl_apply_eq_zero_iff _)
  have hp : f period=0 := (ker _).mpr (Submodule.subset_span (Set.mem_singleton _))
  let h := fun x : Circle => f (Complex.arg (x:ℂ))
  refine ⟨h,?_,?_⟩
  · intro x y
    have eq : Circle.exp (Complex.arg ((x*y:Circle):ℂ)) =
        Circle.exp (Complex.arg (x:ℂ) + Complex.arg (y:ℂ)) := by rw [Circle.exp_add,Circle.exp_arg,Circle.exp_arg,Circle.exp_arg]
    obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp eq
    change _ = _ + (m:ℝ)*period at hm
    have hm' : (m:ℝ)*period=(m:ℤ) • period := by simp
    change f (Complex.arg ((x*y:Circle):ℂ)) = _
    rw [hm,hm',map_add,map_add,map_zsmul,hp,zsmul_zero,add_zero]
  · intro x y he
    have hz : Complex.arg (x:ℂ)-Complex.arg (y:ℂ) ∈ L := (ker _).mp (by
      rw [map_sub,sub_eq_zero]; exact he)
    obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp hz
    have eq : Circle.exp ((q:ℝ)*period)=x/y := by
      change (q:ℝ)*period=_ at hq
      rw [hq,Circle.exp_sub,Circle.exp_arg,Circle.exp_arg]
    refine ⟨q.den,q.den_pos,?_⟩
    rw [←eq]
    have power (u : ℝ) (j : ℕ) : (Circle.exp u)^j=Circle.exp ((j:ℝ)*u) := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,Circle.exp_add]
    rw [power]
    have den : (q.den:ℝ)*(q:ℝ)=(q.num:ℝ) := by
      rw [Rat.cast_def]
      field_simp
    rw [←mul_assoc,den]
    exact Circle.exp_int_mul_two_pi q.num

end
end Erdos132
