import Section8.Counting

namespace Erdos132
open Finset
noncomputable section
open Classical

def groupAt (H : EarlierSections) (w i : ℕ) (a : ℝ) :=
  (block w i).filter (H.R · = a)
def Rich (H : EarlierSections) (k w i : ℕ) : Prop :=
  ∃ a : ℝ, w ≤ k*(groupAt H w i a).card
def richSet (H : EarlierSections) (k b w : ℕ) :=
  (range b).filter (Rich H k w)
def lights (H : EarlierSections) (b w : ℕ) :=
  (range b).filter fun i => ¬ Rich H H.E w i

theorem group_cap (H : EarlierSections) {b w i : ℕ} (hi : i < b)
    (hlen : b*w ≤ H.L) (a : ℝ) :
    4000000*(2*H.E)*H.density*(groupAt H w i a).card ≤ H.n := by
  apply le_trans _ (H.occupancy a)
  apply Nat.mul_le_mul_left
  apply card_le_card
  exact filter_subset_filter _ (block_in ((Nat.mul_le_mul_right w hi).trans hlen))

private theorem change_in_dark (H : EarlierSections) {b w : ℕ} (hw : 0 < w)
    (hlen : b*w ≤ H.L) : (lights H b w).card ≤ (changes H.R H.L).card := by
  have hK := H.positive.2.2.2.1
  have hE := H.constants.2.1
  have sub : lights H b w ⊆ (changes H.R H.L).image (·/w) := by
    intro i hi
    obtain ⟨hi,hdark⟩ := mem_filter.mp hi
    have hend := (Nat.mul_le_mul_right w (mem_range.mp hi)).trans hlen
    change (i+1)*w ≤ H.L at hend
    by_contra hmiss
    have flat : ∀ j, i*w ≤ j → j < (i+1)*w → H.R j = H.R (i*w) := by
      intro j hstart
      induction j, hstart using Nat.le_induction with
      | base => simp
      | succ j hj ih =>
        intro hb
        have hprev := ih (by omega)
        have hn : H.R j = H.R (j+1) := by
          by_contra hn
          apply hmiss
          exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,hn⟩,
            (member_block hw).mp (mem_Ico.mpr ⟨hj,by omega⟩)⟩
        exact hn.symm.trans hprev
    have full : groupAt H w i (H.R (i*w)) = block w i :=
      filter_eq_self.mpr fun j hj => flat j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2
    apply hdark
    refine ⟨H.R (i*w),?_⟩
    rw [full,card_block]
    nlinarith [Nat.mul_le_mul_right w (show 1 ≤ H.E by omega)]
  exact (card_le_card sub).trans card_image_le

set_option maxHeartbeats 1200000 in
theorem chosenScale (H : EarlierSections) :
    ∃ b w : ℕ, 0 < w ∧ H.H₀ < w ∧ 10^6 ≤ b ∧ b*w ≤ H.L ∧ H.L ≤ 2*(b*w) ∧
      b ≤ 2*(richSet H (2*H.E) b w).card ∧ b ≤ 2*(lights H b w).card := by
  classical
  obtain ⟨hn,hd,hs,hk,_⟩ := H.positive
  have he := H.constants.2.1
  have hl : H.L ≠ 0 := by intro h; have := H.chain.1; rw [h,mul_zero] at this; omega
  let q := H.L.log2
  let N := 2^q
  have hN : N ≤ H.L := Nat.log2_self_le hl
  have htrim : H.L < 2*N := by
    have hx := (Nat.log2_lt hl).mp (Nat.lt_succ_self q)
    simpa [N,pow_succ,mul_comm] using hx
  let fails := fun t : ℕ => 2*(richSet H H.E (2^(q-t)) (2^t)).card < 2^(q-t)
  have top : fails q := by
    have hnone : richSet H H.E 1 N = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro i hi
      obtain ⟨hi,a,ha⟩ := mem_filter.mp hi
      have cap := group_cap H (b := 1) (mem_range.mp hi) (by simpa using hN) a
      have dens := H.chain.1
      have big := Nat.mul_le_mul_left (4000000*2*H.density) ha
      have nb : 0 < N := by dsimp [N]; positivity
      nlinarith [Nat.mul_lt_mul_of_pos_left htrim hd, Nat.mul_pos hd nb]
    simp [fails,N,hnone]
  have hzero : ¬ fails 0 := by
    have hfull : richSet H H.E N 1 = range N := by
      apply filter_eq_self.mpr
      intro i hi
      refine ⟨H.R i,?_⟩
      have mem : i ∈ groupAt H 1 i (H.R i) := by simp [groupAt, block]
      have := card_pos.mpr ⟨_,mem⟩
      nlinarith [Nat.mul_le_mul_left H.E this]
    simp [fails,N,hfull]
  let ex : ∃ t, fails t := ⟨q,top⟩
  let t := Nat.find ex
  have ht : fails t := Nat.find_spec ex
  have htq : t ≤ q := Nat.find_min' ex top
  have htpos : t ≠ 0 := by intro h; exact hzero (h ▸ ht)
  obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero htpos
  let v := 2^u
  let w := 2*v
  let b := 2^(q-t)
  have hv : 0 < v := by dsimp [v]; positivity
  have hw : 0 < w := by dsimp [w]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hwidth : 2^t = w := by simp [hu,w,v,pow_succ,mul_comm]
  have hprod : b*w = N := by
    rw [← hwidth]
    dsimp [b,N]
    rw [← pow_add,Nat.sub_add_cancel htq]
  have hlen : b*w ≤ H.L := hprod ▸ hN
  have htrim' : H.L < 2*(b*w) := hprod ▸ htrim
  have hlight : b ≤ 2*(lights H b w).card := by
    change 2*(richSet H H.E b (2^t)).card < b at ht
    rw [hwidth] at ht
    have hsum := filter_card_add_filter_neg_card_eq_card (s := range b) (Rich H H.E w)
    change (richSet H H.E b w).card + (lights H b w).card = _ at hsum
    rw [card_range] at hsum
    omega
  have hlarge : H.H₀ < w := by
    by_contra! hnw
    have hchg := change_in_dark H hw hlen
    have hbc : b ≤ 2*(changes H.R H.L).card := by omega
    have hsmall := Nat.mul_le_mul hbc hnw
    have htime := H.chain.2
    have hdens := H.chain.1
    have hr := H.scaleRoom.2
    have hcp : 0 < (changes H.R H.L).card := by omega
    have a1 := Nat.mul_lt_mul_of_pos_left htrim' hd
    have a2 := Nat.mul_le_mul_left H.density hsmall
    have a3 := Nat.mul_lt_mul_of_pos_left hr hcp
    nlinarith only [htime,hdens,a1,a2,a3, Nat.zero_le ((changes H.R H.L).card*H.H₀*H.density)]
  have half : b ≤ (richSet H H.E (2*b) v).card := by
    have hprev := Nat.find_min ex (show u < Nat.find ex by change u<t; omega)
    have hpow : 2^(q-u) = 2*b := by
      have hsub : q-u = (q-t)+1 := by omega
      rw [hsub,pow_succ]; exact Nat.mul_comm _ _
    change ¬ 2*(richSet H H.E _ v).card < _ at hprev
    rw [hpow] at hprev
    omega
  let P := richSet H (2*H.E) b w
  have children : (richSet H H.E (2*b) v).card ≤ P.card*2 := by
    have mapChild (j : ℕ) (hj : j ∈ richSet H H.E (2*b) v) : j/2 ∈ P := by
      obtain ⟨hj,a,ha⟩ := mem_filter.mp hj
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (by have := mem_range.mp hj; omega), a,?_⟩
      have sub : block v j ⊆ block w (j/2) := by
        intro l hl'
        have hin := mem_Ico.mp hl'
        apply mem_Ico.mpr
        have h1 := Nat.mul_le_mul_right v (show j/2*2 ≤ j by omega)
        have h2 := Nat.mul_le_mul_right v (show j+1 ≤ (j/2+1)*2 by omega)
        dsimp [w]
        constructor <;> nlinarith only [h1,h2,hin.1,hin.2]
      have hcard := card_le_card (filter_subset_filter (H.R · = a) sub)
      change (groupAt H v j a).card ≤ (groupAt H w (j/2) a).card at hcard
      change 2*v ≤ 2*H.E*(groupAt H w (j/2) a).card
      nlinarith only [ha,Nat.mul_le_mul_left H.E hcard]
    calc
      _ ≤ (P ×ˢ range 2).card := card_le_card_of_injOn (fun j => (j/2,j%2))
        (fun j hj => mem_product.mpr ⟨mapChild _ hj, mem_range.mpr (Nat.mod_lt j (by decide : 0<2))⟩)
        (fun x _ y _ heq => by
          have hf := congrArg Prod.fst heq
          have hsnd := congrArg Prod.snd heq
          dsimp at hf hsnd
          omega)
      _ = _ := by simp
  have hP : b ≤ 2*P.card := by omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < P.card by omega)
  obtain ⟨hi,a,ha⟩ := mem_filter.mp hi
  have cap := group_cap H (mem_range.mp hi) hlen a
  have hdens := H.chain.1
  have hbabs : 10^6 ≤ b := by
    have h1 := Nat.mul_le_mul_left (4000000*H.density) ha
    have h2 := Nat.mul_lt_mul_of_pos_left htrim' hd
    have h3 : 4000000*H.density*w < H.density*(2*(b*w)) := by nlinarith only [h1,h2,cap,hdens]
    have hc : 4000000*(H.density*w) < (2*b)*(H.density*w) := by nlinarith only [h3]
    have := Nat.lt_of_mul_lt_mul_right hc
    omega
  exact ⟨b,w,hw,hlarge,hbabs,hlen,htrim'.le,hP,hlight⟩

end
end Erdos132
