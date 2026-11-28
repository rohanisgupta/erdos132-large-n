import Section8.Partners
import Section8.Overlap

namespace Erdos132
open Finset
noncomputable section
open Classical

def colours (H : EarlierSections) (w i : ℕ) := (block w i).image H.R
def kept (H : EarlierSections) (w i : ℕ) :=
  (colours H w i).filter fun a => w ≤ 4*H.M*(groupAt H w i a).card

theorem rim_of_colour {H w i a} (hend : (i+1)*w ≤ H.L)
    (ha : a ∈ colours H w i) : Rim H (groupAt H w i a) a := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
  exact ⟨⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩,(filter_subset ..).trans (block_in hend),
    fun _ h => (mem_filter.mp h).2⟩

theorem colour_of_rich {H k w i a} (hw : 0<w) (h : w ≤ k*(groupAt H w i a).card) :
    a ∈ colours H w i := by
  have hne : 0 < (groupAt H w i a).card := by
    by_contra! hz
    rw [show (groupAt H w i a).card = 0 by omega,mul_zero] at h
    omega
  obtain ⟨j,hj⟩ := card_pos.mp hne
  exact mem_image.mpr ⟨j,(mem_filter.mp hj).1,(mem_filter.mp hj).2⟩

theorem rank_in_blocks {H w i j a c}
    (di : (i+1)*w ≤ H.L) (dj : (j+1)*w ≤ H.L) (hw : 0<w)
    (ha : w ≤ H.D*(groupAt H w i a).card) (hc : w ≤ H.D*(groupAt H w j c).card)
    (hg : Good H w i j) : Ranked H (groupAt H w i a) := by
  exact angularRank (rim_of_colour di (colour_of_rich hw ha)) (rim_of_colour dj (colour_of_rich hw hc))
    ha hc ((card_le_card (palette_mono H (filter_subset ..) (filter_subset ..))).trans hg.2)

private def representative (H : EarlierSections) (w i : ℕ) (a : ℝ) :=
  if h : (groupAt H w i a).Nonempty then h.choose else 0

theorem error_room (H : EarlierSections) {w : ℕ} (hw : H.H₀ < w) :
    100*(H.M^4*H.B) < w := by
  have h := H.scaleRoom.1.trans hw
  nlinarith only [h]

/-- A good partner with a ranked, dense radius group bounds the number of colours. -/
theorem few_colours {H w i j c} (di : (i+1)*w ≤ H.L) (dj : (j+1)*w ≤ H.L)
    (hw : H.H₀<w) (hc : w ≤ (2*H.E)*(groupAt H w j c).card)
    (rank : Ranked H (groupAt H w j c)) (good : Good H w i j) :
    (colours H w i).card < H.M := by
  classical
  by_contra! hmany
  obtain ⟨A,subA,countA⟩ := exists_subset_card_eq hmany
  let obs := representative H w i
  let J := groupAt H w j c
  let T := fun a => palette H.R H.z {obs a} J
  let V := palette H.R H.z (block w i) (block w j)
  have hwpos : 0<w := by omega
  have rimJ : Rim H J c := rim_of_colour dj (colour_of_rich hwpos hc)
  have hm (a) (ha : a ∈ A) : obs a ∈ groupAt H w i a := by
    have ne := (rim_of_colour di (subA ha)).nonempty
    simpa [obs,representative,dif_pos ne] using ne.choose_spec
  have rim (a) (ha : a ∈ A) : Rim H {obs a} a := by
    have hh := mem_filter.mp (hm a ha)
    exact ⟨singleton_nonempty _,singleton_subset_iff.mpr (block_in di hh.1),
      fun x hx => (mem_singleton.mp hx) ▸ hh.2⟩
  have sep (a) (ha : a ∈ A) (b) (hb : b ∈ A) (hne : a ≠ b) :
      (T a ∩ T b).card ≤ H.B := by
    apply compareTables (rim a ha) rimJ (rim b hb) rimJ (single_ranked ..) rank (single_ranked ..) rank
    intro he
    have hp : a*c=b*c := congrArg Prod.snd he
    exact hne (mul_right_cancel₀ (ne_of_gt rimJ.pos) hp)
  have high := overlap_in A T V H.B
    (fun a ha => palette_mono H (singleton_subset_iff.mpr (mem_filter.mp (hm a ha)).1)
      (filter_subset ..)) sep
  have low := sum_floor A (fun a => (T a).card*2) J.card
    (fun a ha => palette_right (rim a ha) rimJ)
  rw [← sum_mul,countA] at low
  rw [countA] at high
  have hV : V.card ≤ H.K*w := good.2
  have mpos := H.positive.2.2.2.2
  have kpos := H.positive.2.2.2.1
  have m2 : H.M^2 ≤ H.M^4 := by
    have hp : 0 < H.M^2 := pow_pos mpos _
    nlinarith only [Nat.mul_le_mul_left (H.M^2) hp]
  have he := (Nat.mul_le_mul_right H.B m2).trans
    (show H.M^4*H.B ≤ w by have := error_room H hw; omega)
  have hh : H.M*J.card ≤ 2*(H.K*w+w) := by omega
  have hleft := Nat.mul_le_mul_left H.M hc
  have hright := Nat.mul_le_mul_left (2*H.E) hh
  have big := Nat.mul_lt_mul_of_pos_right H.constants.2.2.1 hwpos
  have kbound := Nat.mul_le_mul_right (H.E*w) kpos
  change w ≤ 2*H.E*J.card at hc
  nlinarith only [hleft,hright,big,kbound]

/-- Counting the large groups in a nonrich block, with all denominators cleared. -/
theorem retained_mass {H w i} (hw : 0<w) (dark : ¬ Rich H H.E w i)
    (few : (colours H w i).card < H.M) :
    3*w ≤ 4*∑ a ∈ kept H w i, (groupAt H w i a).card ∧
    3*H.E ≤ 4*(kept H w i).card := by
  classical
  let C := colours H w i
  let size := fun a => (groupAt H w i a).card
  let G := kept H w i
  let lost := C.filter fun a => ¬ w ≤ 4*H.M*size a
  have part : (∑ a ∈ G, size a) + (∑ a ∈ lost, size a) = w := by
    have split := sum_filter_add_sum_filter_not C (fun a => w ≤ 4*H.M*size a) size
    have cnt := card_eq_sum_card_image H.R (block w i)
    rw [card_block] at cnt
    exact split.trans cnt.symm
  have h := sum_cap lost (fun a => (4*H.M)*size a) w
    (fun a ha => le_of_lt (lt_of_not_ge (mem_filter.mp ha).2))
  rw [← mul_sum] at h
  have hl : lost.card ≤ H.M := (card_le_card (filter_subset ..)).trans few.le
  have hlost : 4*∑ a ∈ lost, size a ≤ w := by
    apply Nat.le_of_mul_le_mul_left (c := H.M) _ H.positive.2.2.2.2
    nlinarith only [h,Nat.mul_le_mul_right w hl]
  have mass : 3*w ≤ 4*∑ a ∈ G, size a := by omega
  refine ⟨mass,?_⟩
  have hg := sum_cap G (fun a => H.E*size a) w
    (fun a _ => le_of_lt (lt_of_not_ge (fun h => dark ⟨a,h⟩)))
  rw [← mul_sum] at hg
  apply Nat.le_of_mul_le_mul_right (c:=w) _ hw
  nlinarith only [Nat.mul_le_mul_left H.E mass,hg]

end
end Erdos132
