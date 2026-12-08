import Perko.SharpnessTrapping
import Perko.NormalForms

/-! Exact rational certificate for the two wells of the same quadratic field.
The coefficient tables come from the cubic and quartic homological equations
(computed separately). Their required Lie derivative identities and
all numerical bounds are checked here by Lean. -/

namespace Perko.SharpnessWitness
open Set
open scoped BigOperators
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def eps : ℝ := 1 / 2^120
def inner : ℝ := 1 / 2^76
def outer : ℝ := 1 / 2^35
def b : ℝ := -143/120+eps
def e : ℝ := 1-eps
def c : ℝ := 15/16+eps
def X : Field := NormalForms.formIII (-1) b 1 e c

def center (far : Bool) : ℝ := if far then 46/15 else 0
def n (far : Bool) : ℝ := 1-center far
def h (far : Bool) : ℝ := if far then 16583/1800 else 23/120
def tau (far : Bool) : ℝ := if far then 31/15*eps else -eps
def m (far : Bool) : ℝ := 1+tau far
def kappa (far : Bool) : ℝ := if far then -202500/16115071 else 60
def sign (far : Bool) : ℝ := if far then 1 else -1

def Y (far : Bool) (z : Plane) : ℝ := z.2-center far
def V (far : Bool) (z : Plane) : ℝ :=
  n far*(z.1-center far*(b+center far))+m far*Y far z

def coeffEval (d : ℕ) (a : ℕ → ℝ) (y v : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (d+1), a j * y^(d-j)*v^j

def weight (d : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (d+1), |a j| *3^(d-j)

theorem coeffEval_bound (d : ℕ) (a : ℕ → ℝ) {y v r : ℝ}
    (hr : 0≤r) (hy : |y|≤3*r) (hv : |v|≤r) :
    |coeffEval d a y v| ≤ weight d a*r^d := by
  unfold coeffEval weight
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j hj
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hy (d-j)
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hv j
  rw [abs_mul,abs_mul,abs_pow,abs_pow]
  calc
    |a j| * |y|^(d-j)*|v|^j ≤ |a j| *(3*r)^(d-j)*r^j :=
      mul_le_mul (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)) h₂ (by positivity) (by positivity)
    _ = |a j| *3^(d-j)*r^d := by
      rw [mul_pow,mul_assoc (|a j|),mul_assoc (|a j|),mul_assoc,←pow_add,Nat.sub_add_cancel]
      exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)

def E0 (far : Bool) (y v : ℝ) : ℝ := h far*y^2+v^2
def E (far : Bool) (y v : ℝ) : ℝ := E0 far y v-tau far*y*v

def dy (far : Bool) (y v : ℝ) : ℝ :=
  v+(c+m far/n far)*y^2-y*v/n far

def dv (far : Bool) (y v : ℝ) : ℝ :=
  -h far*y+tau far*v+n far*y^2+m far*(dy far y v-v)

theorem chart_direction (far : Bool) (z : Plane) :
    (X z).2 = dy far (Y far z) (V far z) ∧
    n far*(X z).1+m far*(X z).2 = dv far (Y far z) (V far z) := by
  cases far <;>
   constructor <;>
   norm_num [X,NormalForms.formIII,Y,V,dy,dv,center,n,h,tau,m,b,e,c,eps] <;> ring

def a3 (far : Bool) : ℕ → ℝ :=
  if far then (fun
  | 0 => (-1411:ℝ)/744
  | 1 => (225:ℝ)/248
  | 2 => (0:ℝ)/1
  | 3 => (2250:ℝ)/22351
  | _ => 0)
  else (fun
  | 0 => (-659:ℝ)/360
  | 1 => (31:ℝ)/8
  | 2 => (0:ℝ)/1
  | 3 => (10:ℝ)/1
  | _ => 0)

def a4 (far : Bool) : ℕ → ℝ :=
  if far then (fun
  | 0 => (8895:ℝ)/246016
  | 1 => (-1791675:ℝ)/5543048
  | 2 => (-50625:ℝ)/692881
  | 3 => (-202500:ℝ)/16115071
  | 4 => (0:ℝ)/1
  | _ => 0)
  else (fun
  | 0 => (-10447:ℝ)/3840
  | 1 => (-61:ℝ)/8
  | 2 => (15:ℝ)/1
  | 3 => (60:ℝ)/1
  | 4 => (0:ℝ)/1
  | _ => 0)

def e3 (far : Bool) : ℕ → ℝ :=
  if far then (fun
  | 0 => (-31:ℝ)/16*eps^2 + (12001:ℝ)/3600*eps^1
  | 1 => (-31:ℝ)/15*eps^2 + (29:ℝ)/16*eps^1
  | 2 => (1:ℝ)/1*eps^1
  | 3 => (450:ℝ)/721*eps^1
  | _ => 0)
  else (fun
  | 0 => (-31:ℝ)/16*eps^2 + (47:ℝ)/16*eps^1
  | 1 => (1:ℝ)/1*eps^2 + (-109:ℝ)/16*eps^1
  | 2 => (1:ℝ)/1*eps^1
  | 3 => (-30:ℝ)/1*eps^1
  | _ => 0)

def e4 (far : Bool) : ℕ → ℝ :=
  if far then (fun
  | 0 => (3375:ℝ)/3968*eps^1
  | 1 => (345:ℝ)/1442*eps^1
  | 2 => (-3375:ℝ)/178808*eps^1
  | 3 => (3611250:ℝ)/16115071*eps^1
  | 4 => (0:ℝ)/1
  | _ => 0)
  else (fun
  | 0 => (-961:ℝ)/128*eps^1
  | 1 => (23:ℝ)/2*eps^1
  | 2 => (-705:ℝ)/8*eps^1
  | 3 => (-150:ℝ)/1*eps^1
  | 4 => (0:ℝ)/1
  | _ => 0)

def e5 (far : Bool) : ℕ → ℝ :=
  if far then (fun
  | 0 => (-26875125:ℝ)/88688768*eps^1 + (12910666935:ℝ)/21994814464
  | 1 => (-1275525:ℝ)/2771524*eps^1 + (-114132825:ℝ)/392764544
  | 2 => (-362626875:ℝ)/1998268804*eps^1 + (-33785029125:ℝ)/61946332924
  | 3 => (-607500:ℝ)/16115071*eps^1 + (-837590625:ℝ)/8849476132
  | 4 => (-3037500:ℝ)/499567201
  | 5 => (0:ℝ)/1
  | _ => 0)
  else (fun
  | 0 => (1891:ℝ)/128*eps^1 + (-667897:ℝ)/15360
  | 1 => (-263:ℝ)/4*eps^1 + (119639:ℝ)/1920
  | 2 => (-1275:ℝ)/4*eps^1 + (2319:ℝ)/4
  | 3 => (180:ℝ)/1*eps^1 + (-375:ℝ)/4
  | 4 => (-60:ℝ)/1
  | 5 => (0:ℝ)/1
  | _ => 0)

def ang (far : Bool) : ℕ → ℝ :=
  if far then (fun
  | 0 => (15:ℝ)/16*eps^1 + (-12001:ℝ)/7440
  | 1 => (1:ℝ)/1*eps^1 + (15:ℝ)/496
  | 2 => (-15:ℝ)/31
  | 3 => (0:ℝ)/1
  | _ => 0)
  else (fun
  | 0 => (-31:ℝ)/16*eps^1 + (47:ℝ)/16
  | 1 => (1:ℝ)/1*eps^1 + (-47:ℝ)/16
  | 2 => (1:ℝ)/1
  | 3 => (0:ℝ)/1
  | _ => 0)


def W (far : Bool) (y v : ℝ) : ℝ :=
  E far y v + coeffEval 3 (a3 far) y v + coeffEval 4 (a4 far) y v

def polyDot (d : ℕ) (a : ℕ → ℝ) (y v Y' V' : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (d+1), a j *
    ((d-j:ℕ)*y^(d-j-1)*Y'*v^j + y^(d-j)*j*v^(j-1)*V')

theorem HasDerivAt_coeffEval {y v : ℝ → ℝ} {t Y' V' : ℝ}
    (HY : HasDerivAt y Y' t) (HV : HasDerivAt v V' t) (d : ℕ) (a : ℕ → ℝ) :
    HasDerivAt (fun u => coeffEval d a (y u) (v u))
      (polyDot d a (y t) (v t) Y' V') t := by
  unfold coeffEval polyDot
  apply HasDerivAt.fun_sum
  intro j _
  convert ((HY.pow (d-j)).mul (HV.pow j)).const_mul (a j) using 1
  · funext u
    simp only [Pi.pow_apply, Pi.mul_apply]
    ring
  · simp only [Pi.pow_apply]
    ring

def Wdot (far : Bool) (y v Y' V' : ℝ) : ℝ :=
  2*h far*y*Y' + 2*v*V' - tau far*(Y'*v+y*V') +
    polyDot 3 (a3 far) y v Y' V' + polyDot 4 (a4 far) y v Y' V'

theorem HasDerivAt_W {y v : ℝ → ℝ} {t Y' V' : ℝ}
    (HY : HasDerivAt y Y' t) (HV : HasDerivAt v V' t) (far : Bool) :
    HasDerivAt (fun u => W far (y u) (v u)) (Wdot far (y t) (v t) Y' V') t := by
  unfold W Wdot E E0
  convert ((((HY.pow 2).const_mul (h far)).add (HV.pow 2)).sub
    ((HY.mul HV).const_mul (tau far))).add (HasDerivAt_coeffEval HY HV 3 (a3 far))
    |>.add (HasDerivAt_coeffEval HY HV 4 (a4 far)) using 1
  · funext u
    simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
    ring
  · ring

macro "expand_coeff" : tactic =>
  `(tactic| norm_num [coeffEval,polyDot,Finset.sum_range_succ,a3,a4,e3,e4,e5,ang,
    dy,dv,E,E0,h,tau,n,m,c,kappa,center])

set_option maxHeartbeats 2000000 in
theorem Lie_identity (far : Bool) (y v : ℝ) :
    Wdot far y v (dy far y v) (dv far y v) =
      tau far*E far y v+kappa far*(E0 far y v)^2 +
      coeffEval 3 (e3 far) y v+coeffEval 4 (e4 far) y v+coeffEval 5 (e5 far) y v := by
  cases far <;> unfold Wdot <;> expand_coeff <;> ring

theorem angle_identity (far : Bool) (y v : ℝ) :
    y*dv far y v-v*dy far y v =
      -E far y v + coeffEval 3 (ang far) y v := by
  cases far <;> expand_coeff <;> ring

theorem rational_bounds (far : Bool) :
    weight 3 (a3 far) ≤ 128 ∧ weight 4 (a4 far) ≤ 1024 ∧
    weight 3 (e3 far) ≤ 256*eps ∧ weight 4 (e4 far) ≤ 4096*eps ∧
    weight 5 (e5 far) ≤ 32768 ∧ weight 3 (ang far) ≤ 128 ∧
    eps ≤ sign far*tau far ∧ |tau far| ≤ 3*eps ∧
    sign far*kappa far ≤ -1/128 ∧ |kappa far| ≤ 64 ∧ (1:ℝ)/9 ≤ h far := by
  cases far <;> norm_num [weight,Finset.sum_range_succ,a3,a4,e3,e4,e5,ang,sign,tau,kappa,h,eps]


theorem eps_pos : 0<eps := by norm_num [eps]
theorem outer_pos : 0<outer := by norm_num [outer]
theorem inner_pos : 0 < inner := by norm_num [inner]

theorem coordinates_bound (far : Bool) {y v r : ℝ} (hr : 0≤r)
    (he : E0 far y v=r^2) : |y|≤3*r ∧ |v|≤r := by
  have hh := (rational_bounds far).2.2.2.2.2.2.2.2.2.2
  have H := mul_le_mul_of_nonneg_right hh (sq_nonneg y)
  have H₁ : y^2 ≤ (3*r)^2 := by unfold E0 at he; nlinarith [sq_nonneg v]
  have H₂ : v^2 ≤ r^2 := by
    unfold E0 at he
    nlinarith [mul_nonneg ((by norm_num : (0:ℝ)≤1/9).trans hh) (sq_nonneg y)]
  constructor
  · nlinarith [sq_abs y, abs_nonneg y]
  · nlinarith [sq_abs v, abs_nonneg v]

theorem forward_estimates (far : Bool) {y v r : ℝ} (hr : 0≤r) (hb : r≤2*outer)
    (he : E0 far y v=r^2) :
    3/4*r^2 ≤ E far y v ∧ E far y v ≤ 5/4*r^2 ∧
    3/4*r^2 ≤ W far y v ∧ W far y v ≤ 5/4*r^2 ∧
    |coeffEval 3 (e3 far) y v+coeffEval 4 (e4 far) y v+coeffEval 5 (e5 far) y v| ≤
      (eps/8+r^2/1024)*r^2 ∧
    |coeffEval 3 (ang far) y v| ≤ r^2/4 := by
  have heps : 0 ≤ eps := eps_pos.le
  obtain ⟨h3,h4,h5,h6,h7,h8,_,ht,_,_,_⟩ := rational_bounds far
  obtain ⟨hy,hv⟩ := coordinates_bound far hr he
  have hT : |tau far*y*v| ≤ 9*eps*r^2 := by
    rw [abs_mul,abs_mul]
    calc
      |tau far| *|y| *|v| ≤ (3*eps)*(3*r)*r := by gcongr
      _ = _ := by ring
  have H {d : ℕ} {a : ℕ → ℝ} {b₀ : ℝ} (hb₀ : weight d a≤b₀) :
      |coeffEval d a y v| ≤ b₀*r^d :=
    (coeffEval_bound d a hr hy hv).trans (mul_le_mul_of_nonneg_right hb₀ (pow_nonneg hr _))
  have hEr : |E far y v-r^2| ≤ 9*eps*r^2 := by
    simpa [E,he] using hT
  have hWr : |W far y v-r^2| ≤ (9*eps+128*r+1024*r^2)*r^2 := by
    calc
      |W far y v-r^2| =
          |(E far y v-r^2 + coeffEval 3 (a3 far) y v)+coeffEval 4 (a4 far) y v| := by
        congr 1
        unfold W
        ring
      _ ≤ |E far y v-r^2|+|coeffEval 3 (a3 far) y v|+|coeffEval 4 (a4 far) y v| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ 9*eps*r^2 + 128*r^3 + 1024*r^4 := by gcongr <;> apply H <;> assumption
      _ = _ := by ring
  have hbs : r^2≤(2*outer)^2 := pow_le_pow_left₀ hr hb 2
  have hQuarter : 9*eps+128*r+1024*r^2≤1/4 := by
    have hb' := hb
    have hs' := hbs
    norm_num [outer] at hb' hs'
    norm_num [eps]
    linarith
  have hE' : |E far y v-r^2| ≤ r^2/4 := by
    refine hEr.trans ?_
    have Hd := mul_le_mul_of_nonneg_right (show 9*eps ≤ 1/4 by norm_num [eps]) (sq_nonneg r)
    linarith
  have hW' : |W far y v-r^2| ≤ r^2/4 := by
    have Hd := mul_le_mul_of_nonneg_right hQuarter (sq_nonneg r)
    exact hWr.trans (by linarith)
  obtain ⟨hEl,hEu⟩ := abs_le.mp hE'
  obtain ⟨hWl,hWu⟩ := abs_le.mp hW'
  refine ⟨by linarith,by linarith,by linarith,by linarith,?_,?_⟩
  · have Hp : 256*eps*r+4096*eps*r^2 ≤ eps/8 := by
      calc
        _ ≤ 256*eps*(2*outer)+4096*eps*(2*outer)^2 := by gcongr
        _ ≤ _ := by norm_num [eps,outer]
    have Hq : 32768*r^3 ≤ r^2/1024 := by
      have H' := mul_le_mul_of_nonneg_right
        (show 32768*r ≤ 1/1024 from
          (mul_le_mul_of_nonneg_left hb (by norm_num)).trans (by norm_num [outer]))
        (sq_nonneg r)
      linear_combination H'
    calc
      |coeffEval 3 (e3 far) y v+coeffEval 4 (e4 far) y v+coeffEval 5 (e5 far) y v|
          ≤ |coeffEval 3 (e3 far) y v|+|coeffEval 4 (e4 far) y v|+|coeffEval 5 (e5 far) y v| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ (256*eps)*r^3+(4096*eps)*r^4+32768*r^5 := by gcongr <;> apply H <;> assumption
      _ = (256*eps*r+4096*eps*r^2+32768*r^3)*r^2 := by ring
      _ ≤ _ := by gcongr
  · refine (H h8).trans ?_
    have H' := mul_le_mul_of_nonneg_right
      (show 128*r ≤ 1/4 from
        (mul_le_mul_of_nonneg_left hb (by norm_num)).trans (by norm_num [outer])) (sq_nonneg r)
    linear_combination H'


theorem signed_error (far : Bool) (A : ℝ) : |sign far*A|=|A| := by
  cases far <;> simp [sign]

theorem signed_deriv_bounds (far : Bool) {y v r : ℝ} (hr : 0≤r) (hb : r≤2*outer)
    (he : E0 far y v=r^2) :
    let D := sign far * Wdot far y v (dy far y v) (dv far y v)
    ((3/4*eps -64*r^2-(eps/8+r^2/1024))*r^2 ≤ D) ∧
    (D ≤ (4*eps-r^2/128+r^2/1024)*r^2) := by
  obtain ⟨hE,hE',_,_,hErr,_⟩ := forward_estimates far hr hb he
  obtain ⟨_,_,_,_,_,_,ht,ht',hk,hk',_⟩ := rational_bounds far
  have he0 : 0 ≤ E far y v := (by positivity : 0≤3/4*r^2).trans hE
  have ht0 : 0 ≤ sign far*tau far := eps_pos.le.trans ht
  have htu : sign far*tau far ≤ 3*eps := (le_abs_self _).trans ((signed_error far _).le.trans ht')
  have hkl : -64 ≤ sign far*kappa far := by
    have := (neg_abs_le (sign far*kappa far))
    rw [signed_error] at this
    linarith
  have hA := mul_le_mul ht hE (by positivity : 0 ≤ 3/4*r^2) ht0
  have hB := mul_le_mul htu hE' he0 (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) eps_pos.le)
  have hK := mul_le_mul_of_nonneg_right hkl (sq_nonneg (r^2))
  have hK' := mul_le_mul_of_nonneg_right hk (sq_nonneg (r^2))
  let A := coeffEval 3 (e3 far) y v+coeffEval 4 (e4 far) y v+coeffEval 5 (e5 far) y v
  have hm : |sign far*A| ≤ (eps/8+r^2/1024)*r^2 := by rw [signed_error]; exact hErr
  have hL : sign far * Wdot far y v (dy far y v) (dv far y v)
      = (sign far*tau far)*E far y v+(sign far*kappa far)*(r^2)^2+sign far*A := by
    rw [Lie_identity,he]
    dsimp [A]
    ring
  obtain ⟨hEl,hEu⟩ := abs_le.mp hm
  dsimp only
  rw [hL]
  constructor <;> nlinarith [mul_nonneg eps_pos.le (sq_nonneg r)]

theorem inner_positive (far : Bool) {y v r : ℝ} (hr : 0<r) (hb : r≤2*outer)
    (he : E0 far y v=r^2) (hw : W far y v=inner^2) :
    0 < sign far * Wdot far y v (dy far y v) (dv far y v) := by
  have hW := (forward_estimates far hr.le hb he).2.2.1
  rw [hw] at hW
  have H : 0 < 3/4*eps -64*r^2-(eps/8+r^2/1024) := by
    norm_num [inner] at hW
    norm_num [eps]
    linarith
  exact (mul_pos H (sq_pos_of_pos hr)).trans_le (signed_deriv_bounds far hr.le hb he).1

theorem outer_negative (far : Bool) {y v r : ℝ} (hr : 0<r) (hb : r≤2*outer)
    (he : E0 far y v=r^2) (hw : W far y v=outer^2) :
    sign far * Wdot far y v (dy far y v) (dv far y v) < 0 := by
  have hW := (forward_estimates far hr.le hb he).2.2.2.1
  rw [hw] at hW
  have H : 4*eps-r^2/128+r^2/1024 < 0 := by
    norm_num [outer] at hW
    norm_num [eps]
    linarith
  exact (signed_deriv_bounds far hr.le hb he).2.trans_lt (mul_neg_of_neg_of_pos H (sq_pos_of_pos hr))

theorem angular_negative (far : Bool) {y v r : ℝ} (hr : 0<r) (hb : r≤2*outer)
    (he : E0 far y v=r^2) :
    y*dv far y v-v*dy far y v < 0 := by
  obtain ⟨hE,_,_,_,_,hA⟩ := forward_estimates far hr.le hb he
  rw [angle_identity]
  have hp := (le_abs_self _).trans hA
  linarith [sq_pos_of_pos hr]

end
end Perko.SharpnessWitness
