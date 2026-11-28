import Erdos132.Foundation

namespace Erdos132
open Finset
open scoped Pointwise
noncomputable section
open Classical Motion

private theorem conjugate_of_translation (u t : Motion) (hr : t.rot=1) :
    (u*t*u⁻¹).rot=1 ∧ (u*t*u⁻¹).shift=(u.rot:ℂ)*t.shift := by
  constructor
  · simp [hr]
  · simp [hr]

private theorem many_products {U W : Finset Motion} (symm : U⁻¹=U) (sub : W ⊆ U)
    (inj : Set.InjOn Motion.rot (W : Set Motion)) {a b : Motion}
    (ha : a ∈ U) (hb : b ∈ U) (hne : a*b ≠ b*a) :
    W.card^2 ≤ (U^7).card := by
  classical
  let t := a*b*a⁻¹*b⁻¹
  have hi {x : Motion} (hx : x ∈ U) : x⁻¹ ∈ U := symm ▸ inv_mem_inv hx
  have hrot : t.rot=1 := by simp [t, mul_comm,mul_left_comm,mul_assoc]
  have hshift : t.shift≠0 := by
    intro h0
    have he : t=1 := Motion.ext' hrot h0
    apply hne
    calc
      a*b = t*(b*a) := by dsimp [t]; group
      _ = b*a := by rw [he,one_mul]
  have hmem : t ∈ U^4 := by
    have hh := mul_mem_mul (mul_mem_mul (mul_mem_mul ha hb) (hi ha)) (hi hb)
    simpa [pow_succ] using hh
  let f := fun p : Motion × Motion => p.1*t*p.1⁻¹*p.2
  have mapp : ∀ p ∈ W ×ˢ W, f p ∈ U^7 := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_product.mp hp
    have hh := mul_mem_mul (mul_mem_mul (mul_mem_mul (sub h1) hmem) (hi (sub h1))) (sub h2)
    change f p ∈ ((U * U^4) * U) * U at hh
    rwa [← pow_succ', ← pow_succ, ← pow_succ] at hh
  have injf : Set.InjOn f (W ×ˢ W : Finset _) := by
    rintro ⟨x,y⟩ hp ⟨z,v⟩ hq he
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    obtain ⟨hz,hv⟩ := mem_product.mp hq
    change x*t*x⁻¹*y=z*t*z⁻¹*v at he
    have same := congrArg Motion.rot he
    simp only [rot_mul (x*t*x⁻¹),rot_mul (z*t*z⁻¹),
      (conjugate_of_translation x t hrot).1,(conjugate_of_translation z t hrot).1,one_mul] at same
    obtain rfl : y=v := inj hy hv same
    have eq := congrArg Motion.shift (mul_right_cancel he)
    rw [(conjugate_of_translation x t hrot).2,(conjugate_of_translation z t hrot).2] at eq
    exact Prod.ext (inj hx hz (Circle.ext (mul_right_cancel₀ hshift eq))) rfl
  simpa [pow_two] using card_le_card_of_injOn f mapp injf

private theorem popular_fibre (A U : Finset Motion) (Q : ℕ) (hA : A.Nonempty)
    (pop : ∀ u ∈ U, A.card < 2*Q*(A.filter (fun a => a*u ∈ A)).card) :
    ∃ a ∈ A, U.card ≤ 2*Q*(U.filter (fun u => a*u ∈ A)).card := by
  classical
  let f := fun a : Motion => (U.filter (fun u => a*u ∈ A)).card
  obtain ⟨a,ha,hmax⟩ := exists_max_image A f hA
  refine ⟨a,ha,?_⟩
  have hl := sum_floor U (fun u => 2*Q*(A.filter (fun a => a*u ∈ A)).card) A.card
    (fun u hu => (pop u hu).le)
  rw [←mul_sum] at hl
  have flip : (∑ u ∈ U, (A.filter (fun a => a*u ∈ A)).card) = ∑ a ∈ A, f a := by
    simp only [f,card_eq_sum_ones,sum_filter]
    rw [sum_comm]
  rw [flip] at hl
  have hu := sum_cap A f (f a) hmax
  apply Nat.le_of_mul_le_mul_right (c:=A.card) _ (card_pos.mpr hA)
  change U.card*A.card ≤ (2*Q*f a)*A.card
  nlinarith only [hl, Nat.mul_le_mul_left (2*Q) hu]

/-- §7, small products of direct motions. J is the reciprocal of γ.
The integer 4Q²J is the reciprocal of the retained proportion g. -/
theorem small_products (O : Outside) (S T : Finset Motion) (k J Q s : ℕ)
    (hQ : Q=(k*J)^2) (hq : 0<Q) (_hJ : 0<J)
    (large : 4096*Q^19*J < s) (hs : s ≤ J*S.card) (ht : s ≤ J*T.card)
    (hprod : (S⁻¹*T).card ≤ k*s) (hinj : Set.InjOn Motion.rot (S:Set Motion)) (p : ℂ) :
    ∃ V : Finset Motion, V ⊆ S ∧ s ≤ (4*Q^2*J)*V.card ∧
      ∃ o : ℂ, ∃ R : ℝ, ∀ v ∈ V, dist (v.act p) o=R := by
  classical
  let A := S⁻¹
  have hAc : A.card=S.card := card_inv S
  have hsize : 4096*Q^19 < A.card := by
    rw [hAc]
    by_contra! bad
    have h := Nat.mul_le_mul_left J bad
    nlinarith only [h,large,hs]
  have hT : 0<T.card := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,mul_zero] at ht
    omega
  have hA : A.Nonempty := card_pos.mp (by omega)
  have hdiff : (A*A⁻¹).card ≤ Q*A.card := by
    have rz := ruzsa_triangle_inequality_mulInv_mul_mul A T A
    have hp := Nat.mul_le_mul hprod hprod
    change (A*T).card*(A*T).card ≤ _ at hp
    have scale := Nat.mul_le_mul_left (k^2) (Nat.mul_le_mul hs ht)
    apply Nat.le_of_mul_le_mul_right (c:=T.card) _ hT
    rw [←hAc] at scale
    rw [hQ]
    nlinarith only [rz,hp,scale]
  obtain ⟨U,hsym,hu,hpop,hpow⟩ := O.popular A Q hA hq hdiff
  obtain ⟨a,ha,hf⟩ := popular_fibre A U Q hA hpop
  let W := U.filter (fun u => a*u ∈ A)
  change U.card ≤ 2*Q*W.card at hf
  have hW : A.card ≤ 4*Q^2*W.card := by nlinarith only [hu,Nat.mul_le_mul_left (2*Q) hf]
  have hinv {u : Motion} (hm : u ∈ A) : u⁻¹ ∈ S := by
    have h := inv_mem_inv hm
    simpa [A] using h
  have hrot : Set.InjOn Motion.rot (W : Set Motion) := by
    intro x hx y hy he
    have h1 := hinv (mem_filter.mp hx).2
    have h2 := hinv (mem_filter.mp hy).2
    have hh := hinj h1 h2 (by simp [he])
    exact mul_left_cancel (inv_injective hh)
  have abelU (u) (hu' : u ∈ U) (v) (hv : v ∈ U) : u*v=v*u := by
    apply Classical.byContradiction
    intro hne
    have hl := many_products hsym (show W ⊆ U from filter_subset ..) hrot hu' hv hne
    have emb : (U^7).card ≤ (A*U^7*A⁻¹).card := card_le_card_of_injOn (fun x => a*x*a⁻¹)
      (fun x hx => mul_mem_mul (mul_mem_mul ha hx) (inv_mem_inv ha))
      (fun x _ y _ he => mul_left_cancel (mul_right_cancel he))
    have hu7 := hpow 7 (by decide)
    have upp : W.card^2 ≤ 128*Q^15*A.card := hl.trans (emb.trans (by simpa using hu7))
    have low := Nat.mul_le_mul hW hW
    have high := Nat.mul_le_mul_left (16*Q^4) upp
    have strict := Nat.mul_lt_mul_of_pos_right hsize (card_pos.mpr hA)
    nlinarith only [low,high,strict, Nat.zero_le (Q^19*A.card)]
  have hw2 : 1<W.card := by
    have hp : Q^2 ≤ Q^19 := Nat.pow_le_pow_right hq (by decide)
    apply Nat.lt_of_not_ge
    intro h
    nlinarith only [Nat.mul_le_mul_left (4*Q^2) h,hW,hsize,hp,Nat.zero_le (Q^19)]
  have ex : ∃ u ∈ W, u.rot ≠ 1 := by
    apply Classical.byContradiction
    intro hn
    push_neg at hn
    have hle : W.card ≤ 1 := card_le_one.mpr (fun x hx y hy => hrot hx hy ((hn x hx).trans (hn y hy).symm))
    omega
  obtain ⟨u,hum,hne⟩ := ex
  have nz : 1-(u.rot:ℂ) ≠ 0 := sub_ne_zero.mpr (fun eq => hne (Circle.ext eq.symm))
  let o := u.shift/(1-(u.rot:ℂ))
  have unique (x : ℂ) : u.act x=x ↔ x=o := by
    dsimp [act,o]
    rw [eq_div_iff nz]
    constructor <;> intro h <;> linear_combination -h
  have fixed (v) (hv : v ∈ W) : v.act o=o := by
    apply (unique _).mp
    rw [←act_mul,abelU u (mem_filter.mp hum).1 v (mem_filter.mp hv).1,act_mul,(unique _).mpr rfl]
  let V := W.image (fun v => (a*v)⁻¹)
  have cv : V.card=W.card := card_image_of_injective _ (fun _ _ h => mul_left_cancel (inv_injective h))
  refine ⟨V,?_,?_,o,dist (a⁻¹.act p) o,?_⟩
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    exact hinv (mem_filter.mp hw).2
  · rw [cv]
    rw [←hAc] at hs
    nlinarith only [hs,Nat.mul_le_mul_left J hW]
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    rw [mul_inv_rev,act_mul]
    calc
      _ = dist (w.act (w⁻¹.act (a⁻¹.act p))) (w.act o) := (dist_act w _ o).symm
      _ = _ := by rw [act_act_inv,fixed w hw]

end
end Erdos132
