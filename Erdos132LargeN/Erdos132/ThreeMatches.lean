import Erdos132.Foundation

namespace Erdos132
noncomputable section
open Classical

def area (a b c : ℂ) :=
  (b.re-a.re)*(c.im-a.im)-(b.im-a.im)*(c.re-a.re)

def euclidSq (p q : ℂ) := (p.re-q.re)^2+(p.im-q.im)^2

theorem euclidSq_eq (p q : ℂ) : euclidSq p q=(dist p q)^2 := by
  simp [euclidSq,dist_eq_norm,Complex.sq_norm,Complex.normSq_apply]; ring

structure Form where
  (x y k : ℝ)
def Form.eval (f : Form) (p : ℂ) := f.x*p.re+f.y*p.im+f.k
private def combine (a b : ℝ) (f g : Form) : Form :=
  ⟨a*f.x+b*g.x,a*f.y+b*g.y,a*f.k+b*g.k⟩
private theorem eval_combine (a b : ℝ) (f g : Form) (p : ℂ) :
    (combine a b f g).eval p=a*f.eval p+b*g.eval p := by
  simp [combine,Form.eval]; ring

/-- One subtracted equation gives a linear form in the first observer. -/
private def rowForm (a b c d : ℂ) : Form := ⟨b.re-a.re,b.im-a.im,
  (d.re^2+d.im^2-c.re^2-c.im^2-b.re^2-b.im^2+a.re^2+a.im^2)/2⟩
private theorem row_identity {p q a b c d : ℂ} (h₁ : dist p a=dist q c) (h₂ : dist p b=dist q d) :
    (d.re-c.re)*q.re+(d.im-c.im)*q.im=(rowForm a b c d).eval p := by
  have h1 : euclidSq p a=euclidSq q c := by rw [euclidSq_eq,euclidSq_eq,h₁]
  have h2 : euclidSq p b=euclidSq q d := by rw [euclidSq_eq,euclidSq_eq,h₂]
  dsimp [euclidSq,rowForm,Form.eval] at *
  linear_combination (h2-h1)/2

/-- The remaining squared equation after solving the two linear rows. -/
private def residual (a b : ℂ) (f g : Form) : Quad :=
  ⟨f.x^2+g.x^2-1,2*(f.x*f.y+g.x*g.y),f.y^2+g.y^2-1,
    2*(f.x*(f.k-b.re)+g.x*(g.k-b.im)+a.re),
    2*(f.y*(f.k-b.re)+g.y*(g.k-b.im)+a.im),
    (f.k-b.re)^2+(g.k-b.im)^2-a.re^2-a.im^2⟩
private theorem eval_residual (a b : ℂ) (f g : Form) (p : ℂ) :
    (residual a b f g).atPoint p=euclidSq ⟨f.eval p,g.eval p⟩ b-euclidSq p a := by
  simp [residual,Quad.atPoint,euclidSq,Form.eval]; ring

private theorem quadratic_part {f : Quad} (h : ∀ z, f.atPoint z=0) :
    f.xx=0 ∧ f.xy=0 ∧ f.yy=0 := by
  have h0 := h 0; have h1 := h 1; have hm := h (-1)
  have hi := h Complex.I; have hn := h (-Complex.I); have hp := h (1+Complex.I)
  simp [Quad.atPoint] at h0 h1 hm hi hn hp
  exact ⟨by linarith,by linarith,by linarith⟩

private theorem direct_of_forms (f g : Form) (pos : 0<f.x*g.y-f.y*g.x)
    (cx : f.x^2+g.x^2-1=0) (cxy : 2*(f.x*f.y+g.x*g.y)=0) (cy : f.y^2+g.y^2-1=0) :
    ∃ m : Motion, ∀ p : ℂ, m.act p=⟨f.eval p,g.eval p⟩ := by
  have dot : f.x*f.y+g.x*g.y=0 := by linarith
  have det : (f.x*g.y-f.y*g.x)^2=1 := by
    calc _ = (f.x^2+g.x^2)*(f.y^2+g.y^2)-(f.x*f.y+g.x*g.y)^2 := by ring
         _ = 1 := by rw [show f.x^2+g.x^2=1 by linarith,show f.y^2+g.y^2=1 by linarith,dot]; norm_num
  have one : f.x*g.y-f.y*g.x=1 := by
    rcases sq_eq_one_iff.mp det with h|h <;> linarith
  have zero : (f.y+g.x)^2+(g.y-f.x)^2=0 := by linear_combination cx+cy-2*one
  have xx : f.y= -g.x := by nlinarith [sq_nonneg (g.y-f.x),sq_nonneg (f.y+g.x)]
  have yy : g.y=f.x := by nlinarith [sq_nonneg (g.y-f.x),sq_nonneg (f.y+g.x)]
  let z : ℂ := ⟨f.x,g.x⟩
  have norm : ‖z‖=1 := by
    have sq : ‖z‖^2=1 := by rw [Complex.sq_norm,Complex.normSq_apply]; dsimp [z]; nlinarith
    nlinarith [norm_nonneg z]
  refine ⟨⟨⟨z,mem_sphere_zero_iff_norm.mpr norm⟩,⟨f.k,g.k⟩⟩,?_⟩
  intro p
  apply Complex.ext <;> simp [Motion.act,Form.eval,z,Complex.mul_re,Complex.mul_im,xx,yy] <;> ring

def constantOne : Quad := ⟨0,0,0,0,0,1⟩
theorem constantOne_nonzero : ∃ z, constantOne.atPoint z≠0 := ⟨0,by norm_num [constantOne,Quad.atPoint]⟩

/-- §6, three matched squared distances between triangles of the same strict
orientation yield either one exceptional quadratic equation or one direct motion.
The second row determinant is inverted only after proving it is nonzero. -/
theorem three_matches (a b c d e f : ℂ) (sign : 0<area a b c*area d e f) :
    ∃ Z : Quad, (∃ x, Z.atPoint x≠0) ∧ ∃ m : Motion, ∀ p q,
      dist p a=dist q d → dist p b=dist q e → dist p c=dist q f →
      Z.atPoint p=0 ∨ m.act p=q := by
  let D := area d e f
  have nz : D≠0 := by intro h; change area d e f=0 at h; rw [h,mul_zero] at sign; exact lt_irrefl _ sign
  let u := rowForm a b d e
  let v := rowForm a c d f
  let l := combine ((f.im-d.im)/D) (-(e.im-d.im)/D) u v
  let r := combine (-(f.re-d.re)/D) ((e.re-d.re)/D) u v
  have solve {p q : ℂ} (h1 : dist p a=dist q d) (h2 : dist p b=dist q e) (h3 : dist p c=dist q f) :
      (⟨l.eval p,r.eval p⟩ : ℂ)=q := by
    have eq1 : _=u.eval p := row_identity h1 h2
    have eq2 : _=v.eval p := row_identity h1 h3
    apply Complex.ext <;> dsimp only [l,r] <;>
      rw [eval_combine,←eq1,←eq2] <;> field_simp [nz] <;> dsimp [D,area] <;> ring
  let Z := residual a d l r
  by_cases nonzero : ∃ z, Z.atPoint z≠0
  · refine ⟨Z,nonzero,1,?_⟩
    intro p q h1 h2 h3
    apply Or.inl
    change (residual a d l r).atPoint p=0
    rw [eval_residual,solve h1 h2 h3,euclidSq_eq,euclidSq_eq,h1,sub_self]
  · push_neg at nonzero
    have hp := quadratic_part nonzero
    have det : l.x*r.y-l.y*r.x=area a b c/D := by
      dsimp only [l,r,combine,u,v,rowForm]
      field_simp [nz]
      dsimp [D,area]
      ring
    have pos : 0<l.x*r.y-l.y*r.x := by
      rw [det,div_pos_iff]
      exact mul_pos_iff.mp sign
    obtain ⟨m,hm⟩ := direct_of_forms l r pos hp.1 hp.2.1 hp.2.2
    exact ⟨constantOne,constantOne_nonzero,m,fun p q h1 h2 h3 => Or.inr ((hm p).trans (solve h1 h2 h3))⟩

end
end Erdos132
