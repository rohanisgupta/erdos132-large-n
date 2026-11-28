import Erdos132.Failure
import Erdos132.ThreeMatches
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

namespace Erdos132
open Finset
noncomputable section
open Classical

/-- A strictly convex chain in one quadrant of chord directions. Coordinates
strictly increase along the chain and all increasing triples turn left. -/
structure AcuteChain (X : Finset ℂ) where
  (ell : ℕ) (P : ℕ → ℂ)
  mem : ∀ i<ell, P i∈X
  reMono : StrictMonoOn (fun i => (P i).re) (range ell : Finset ℕ)
  imMono : StrictMonoOn (fun i => (P i).im) (range ell : Finset ℕ)
  turn : ∀ i j k, i<j → j<k → k<ell → 0<area (P i) (P j) (P k)

theorem AcuteChain.injective {X} (H : AcuteChain X) : Set.InjOn H.P (range H.ell : Finset ℕ) :=
  fun _ hi _ hj he => H.reMono.injOn hi hj (congrArg Complex.re he)

theorem AcuteChain.length_le {X} (H : AcuteChain X) : H.ell ≤ X.card := by
  simpa using card_le_card_of_injOn H.P (fun i (hi : i∈range H.ell) => H.mem i (mem_range.mp hi)) H.injective

/-- A strictly exposing real functional at an extreme vertex of a finite hull. -/
private theorem exposed (Y : Finset ℂ) (p : ℂ) (hp : p∈layer Y) :
    ∃ u v : ℝ, ∀ q∈Y, q≠p → u*q.re+v*q.im < u*p.re+v*p.im := by
  have ex := (mem_filter.mp hp).2
  rw [(convex_convexHull ℝ _).mem_extremePoints_iff_mem_diff_convexHull_diff] at ex
  have miss : p ∉ convexHull ℝ ((Y.erase p:Set ℂ)) := by
    intro h
    have ss : (↑(Y.erase p) : Set ℂ) ⊆ convexHull ℝ (Y:Set ℂ) \ {p} := fun q hq =>
      ⟨subset_convexHull ℝ _ (mem_erase.mp hq).2,(mem_erase.mp hq).1⟩
    exact ex.2 (convexHull_mono ss h)
  obtain ⟨f,c,left,right⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (Y.erase p).finite_toSet.isClosed_convexHull miss
  have coords (x : ℂ) : f x=f 1*x.re+f Complex.I*x.im := by
    have eq : x=x.re • (1:ℂ)+x.im • Complex.I := by apply Complex.ext <;> simp [Complex.real_smul,Complex.mul_re,Complex.mul_im]
    conv_lhs => rw [eq,map_add,map_smul,map_smul]
    simp [smul_eq_mul,mul_comm]
  refine ⟨f 1,f Complex.I,?_⟩
  intro q hq hn
  rw [←coords,←coords]
  exact (left q (subset_convexHull ℝ _ (mem_erase.mpr ⟨hn,hq⟩))).trans right

private def signCoord (positive : Bool) (x : ℝ) := if positive then x else -x
private def reflectAxes (t : Bool × Bool) (p : ℂ) : ℂ :=
  ⟨signCoord t.1 p.re,signCoord t.2 p.im⟩

private theorem axes_dist (t : Bool × Bool) (p q : ℂ) : dist (reflectAxes t p) (reflectAxes t q)=dist p q := by
  have sq : euclidSq (reflectAxes t p) (reflectAxes t q)=euclidSq p q := by
    rcases t with ⟨a,b⟩; cases a <;> cases b <;> simp [reflectAxes,signCoord,euclidSq] <;> ring
  rw [euclidSq_eq,euclidSq_eq] at sq
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp sq

private def supports (S : Finset ℂ) : Prop :=
  ∀ p ∈ S, ∃ u v : ℝ, 0≤u ∧ 0≤v ∧ ∀ q∈S, q≠p → u*q.re-v*q.im < u*p.re-v*p.im

private theorem supported_chain {S X : Finset ℂ} (sub : S ⊆ X) (supp : supports S) :
    ∃ H : AcuteChain X, H.ell=S.card := by
  have rise {p q : ℂ} (hp : p∈S) (hq : q∈S) (hne : p≠q) (dx : p.re≤q.re) : p.im<q.im := by
    obtain ⟨u,v,hu,hv,sp⟩ := supp p hp
    have ineq := sp q hq hne.symm
    apply lt_of_not_ge; intro dy
    nlinarith only [ineq,mul_nonneg hu (sub_nonneg.mpr dx),mul_nonneg hv (sub_nonneg.mpr dy)]
  have inj : Set.InjOn Complex.re S := by
    intro p hp q hq he
    apply Classical.byContradiction; intro hn
    exact (rise hp hq hn he.le).asymm (rise hq hp (Ne.symm hn) he.ge)
  let T := S.image Complex.re
  have cT : T.card=S.card := card_image_of_injOn inj
  choose! pt spt value using fun x (hx : x∈T) => mem_image.mp hx
  let P := fun i : ℕ => if h : i<S.card then pt (T.orderEmbOfFin cT ⟨i,h⟩) else 0
  have inS (i) (hi : i<S.card) : P i∈S := by
    simp only [P,dif_pos hi]
    exact spt _ (T.orderEmbOfFin_mem cT _)
  have re (i) (hi : i<S.card) : (P i).re=T.orderEmbOfFin cT ⟨i,hi⟩ := by
    simp only [P,dif_pos hi]; exact value _ (T.orderEmbOfFin_mem cT _)
  have mono : StrictMonoOn (fun i => (P i).re) (range S.card : Finset ℕ) := by
    intro i hi j hj lt
    change (P i).re < (P j).re
    rw [re i (mem_range.mp hi),re j (mem_range.mp hj)]
    exact (T.orderEmbOfFin cT).strictMono (show (⟨i,_⟩:Fin S.card)<⟨j,_⟩ from lt)
  refine ⟨⟨S.card,P,fun i hi => sub (inS i hi),mono,?_,?_⟩,rfl⟩
  · intro i hi j hj lt
    have hr := mono hi hj lt
    exact rise (inS _ (mem_range.mp hi)) (inS _ (mem_range.mp hj)) (fun he => hr.ne (congrArg Complex.re he)) hr.le
  · intro i j k ij jk lim
    have hi : i<S.card := by omega
    have hj : j<S.card := by omega
    have x1 := mono (mem_range.mpr hi) (mem_range.mpr hj) ij
    have x2 := mono (mem_range.mpr hj) (mem_range.mpr lim) jk
    obtain ⟨u,v,hu,hv,sp⟩ := supp (P j) (inS _ hj)
    have lo := sp (P i) (inS _ hi) (fun h => x1.ne (congrArg Complex.re h))
    have up := sp (P k) (inS _ lim) (fun h => x2.ne' (congrArg Complex.re h))
    have prod : 0<v*area (P i) (P j) (P k) := by
      dsimp [area]
      nlinarith only [mul_pos (sub_pos.mpr lo) (sub_pos.mpr x2),mul_pos (sub_pos.mpr up) (sub_pos.mpr x1)]
    exact pos_of_mul_pos_right prod hv

/-- Apply one common reflection of the coordinate axes to the whole plane.
The four possible sign pairs for exposing functionals supply a large chain. -/
theorem acute_from_failure (O : Outside) (X : Finset ℂ) (large : 5≤X.card) (bad : ¬conclusion X) :
    ∃ Y : Finset ℂ, Y.card=X.card ∧ FailureCounts Y ∧ 2*(distances Y).card≤Y.card ∧
      ∃ H : AcuteChain Y, Y.card≤24*H.ell := by
  obtain ⟨fail,rank,Y,sY,size⟩ := failure_data O X large bad
  let L := layer Y
  choose! u v strict using fun p (hp : p∈L) => exposed Y p hp
  let tag := fun p => (decide (0≤u p),decide (v p≤0))
  let ser := fun t => L.filter (tag · = t)
  obtain ⟨t,_,maximal⟩ := exists_max_image (univ : Finset (Bool × Bool)) (fun t => (ser t).card) univ_nonempty
  have floor : L.card≤4*(ser t).card := by
    rw [card_eq_sum_card_fiberwise (s:=L) (t:=univ) (f:=tag) (fun _ _ => mem_univ _)]
    simpa [ser] using sum_cap univ (fun t => (ser t).card) _ maximal
  let f := reflectAxes t
  let S := (ser t).image f
  let Z := X.image f
  have isom (p q : ℂ) : dist (f p) (f q)=dist p q := axes_dist t p q
  have inj : Function.Injective f := fun p q he => dist_eq_zero.mp (by rw [←isom p q]; simp [he])
  have cZ : Z.card=X.card := card_image_of_injective _ inj
  have cs : S.card=(ser t).card := card_image_of_injective _ inj
  have subY {p : ℂ} (hp : p∈ser t) := (mem_filter.mp (mem_filter.mp hp).1).1
  have ss : S⊆Z := image_subset_image (fun p hp => sY (subY hp))
  have supp : supports S := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    refine ⟨|u a|,|v a|,abs_nonneg _,abs_nonneg _,?_⟩
    intro q hq hn
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hq
    have h := strict a (mem_filter.mp ha).1 b (subY hb) (fun he => hn (congrArg f he))
    have et := (mem_filter.mp ha).2
    change (decide (0≤u a),decide (v a≤0))=t at et
    simp only [f,reflectAxes,←et,signCoord,decide_eq_true_eq]
    split_ifs with h1 h2 h2
    · rw [abs_of_nonneg h1,abs_of_nonpos h2]; linarith
    · rw [abs_of_nonneg h1,abs_of_pos (lt_of_not_ge h2)]; linarith
    · rw [abs_of_neg (lt_of_not_ge h1),abs_of_nonpos h2]; linarith
    · rw [abs_of_neg (lt_of_not_ge h1),abs_of_pos (lt_of_not_ge h2)]; linarith
  obtain ⟨H,ell⟩ := supported_chain ss supp
  have eqL : lengths Z Z=lengths X X := by
    ext d; constructor
    · intro hd
      obtain ⟨⟨x,y⟩,hm,ed⟩ := mem_image.mp hd
      obtain ⟨hx,hy⟩ := mem_product.mp hm
      obtain ⟨p,hp,ex⟩ := mem_image.mp hx
      obtain ⟨q,hq,ey⟩ := mem_image.mp hy
      apply mem_image.mpr
      exact ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,(isom p q).symm.trans (by rwa [ex,ey])⟩
    · intro hd
      obtain ⟨⟨x,y⟩,hm,ed⟩ := mem_image.mp hd
      exact mem_image.mpr ⟨(f x,f y),mem_product.mpr ⟨mem_image_of_mem f (mem_product.mp hm).1,
        mem_image_of_mem f (mem_product.mp hm).2⟩,(isom x y).trans ed⟩
  refine ⟨Z,cZ,counts_similarity fail f 1 (by norm_num) inj (fun p q => by simp [sqDist,f,axes_dist]),?_,H,?_⟩
  · simpa only [distances,eqL,cZ] using rank
  · rw [cZ,ell,cs]
    change X.card<3*L.card at size
    omega

end
end Erdos132
