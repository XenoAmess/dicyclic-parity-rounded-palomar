module

public import Std

@[expose] public section
instance (priority := high) Dicyclic.nonzero4 : NeZero 4 := ⟨Nat.succ_ne_zero 3⟩
instance (priority := high) Dicyclic.nonzero2 : NeZero 2 := ⟨Nat.succ_ne_zero 1⟩
section -- Bounds

/-!
Positive series truncated at L = 7. All summands are computed by the
Lean kernel, with no input tables. The coordinates j and J are shifted
up by 7. The outer sum uses p = j + J and l = a + b where a, b are
flag gaps, so its signed displacement is p − 14 − s − e.

Write P(n) = odd(n) / 2^tri(n). Each flag weight has common denominator
W. Each kernel summand has denominator K. This is checked in weight_exact,
summand_exact and tail_exact. The four certificates compare integers after
clearing the common scale W²K. The analytic majorant on the omitted tails
and the identification with the group probabilities are separate steps.
-/

namespace Dicyclic.Bounds

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048

def sigma : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => sigma n f + f n

def odd : Nat → Nat
  | 0 => 1
  | n+1 => odd n * (2^(n+1)-1)

def tri (n : Nat) := n*(n+1)/2

/-- Number of binary r by c matrices spanning a fixed nonzero vector.
The r = 0 row is a dummy value multiplied by zero. Expose the first
column, separating zero, the specified vector, and all other choices.
The last case lifts every remaining column in two ways. -/
def hit : Nat → Nat → Nat
  | 0, _ => 0
  | _+1, 0 => 0
  | r+1, c+1 => hit (r+1) c + 2^((r+1)*c) + (2^(r+1)-2)*2^c*hit r c
termination_by structural _ c => c

def W := 2^112 * odd 14
def K := 2^1500 * odd 23 * odd 23
def scale := W * W * K

def exponent (s e j a : Nat) : Nat :=
  let x := j - a
  (x*x + j*j + 84 + 14*s + 7*e) - (13+s)*x - (13+s+e)*j

def weight (s e j a : Nat) : Nat :=
  2^(112 + tri a - exponent s e j a) * (odd 14 / odd a)

/-- Group flag pairs by p and l, reconstructing J = p − j, b = l − a. -/
def mass (s e p l : Nat) : Nat :=
  sigma (p+1) fun j =>
    if j ≤ 14 ∧ p-j ≤ 14 then
      sigma (l+1) fun a =>
        if a ≤ j ∧ l-a ≤ p-j then weight s e j a * weight s e (p-j) (l-a) else 0
    else 0

def summand (s e p l t : Nat) (top : Bool) : Nat :=
  let h := t + (p - (14+s+e))
  let k := t + (14+s+e-p)
  let r := k+l
  let c := h+e
  let q := 2^(r*c)
  let b := if top then q + (2^k-1)*hit r c else 2^k*q
  (odd 23 / odd h) * (odd 23 / odd k) * b * 2^(1500 + tri h + tri k - (h*k+k+r*c))

def subtotal (s e p : Nat) (top : Bool) : Nat :=
  sigma (p+1) fun l => mass s e p l * sigma 8 (fun t => summand s e p l t top)

def truncated (s e : Nat) (top : Bool) := sigma 29 (fun p => subtotal s e p top)

def tail := 512 * (432 * (scale / 2^56) + 81 * (scale / 2^64))

def bracket (s e target : Nat) : Prop :=
  target * (truncated s e false + tail) < truncated s e true * 10^12 ∧
  (truncated s e true + tail) * 10^12 < (target+1) * truncated s e false


/-- Every odd denominator product divides its larger counterpart. -/
theorem odd_div {a n : Nat} (h : a ≤ n) : odd n / odd a * odd a = odd n := by
  apply Nat.div_mul_cancel
  induction n with
  | zero =>
    have : a = 0 := by omega
    subst a
    exact Nat.dvd_refl _
  | succ n ih =>
    by_cases he : a = n+1
    · subst a
      exact Nat.dvd_refl _
    · rw [odd]
      exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_right _ _)

private def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, f => allBelow n f && f n

private theorem checked {n i : Nat} {f : Nat → Bool} (h : allBelow n f = true)
    (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    by_cases eq : i = n
    · subst i
      exact h.2
    · exact ih h.1 (by omega)

def signed (s e j a : Nat) : Int :=
  let y := (j:Int)-7
  let x := y-a
  x*(x+1-s) + y*(y+1-e-s)

private theorem offsets :
    allBelow 2 (fun s => allBelow 2 (fun e => allBelow 15 (fun j => allBelow (j+1)
      (fun a => decide ((exponent s e j a : Int) = signed s e j a ∧
        exponent s e j a ≤ 112))))) = true := by decide +kernel

/-- Shifted natural coordinates encode exactly the signed exponent. -/
theorem exponent_correct {s e j a : Nat} (hs : s ≤ 1) (he : e ≤ 1)
    (hj : j ≤ 14) (ha : a ≤ j) :
    (exponent s e j a : Int) = signed s e j a ∧ exponent s e j a ≤ 112 := by
  have h := checked (i := s) offsets (by omega)
  have h' := checked (i := e) h (by omega)
  have h'' := checked (i := j) h' (by omega)
  exact of_decide_eq_true (checked (i := a) h'' (by omega))

theorem weight_exact {s e j a : Nat} (hs : s ≤ 1) (he : e ≤ 1)
    (hj : j ≤ 14) (ha : a ≤ j) :
    weight s e j a * 2^(exponent s e j a) * odd a = W * 2^(tri a) := by
  have h := (exponent_correct hs he hj ha).2
  have hd := odd_div (Nat.le_trans ha hj)
  have hp := Nat.pow_sub_mul_pow 2 (show exponent s e j a ≤ 112 + tri a by omega)
  unfold weight W
  rw [Nat.mul_right_comm _ (odd 14 / odd a), hp, Nat.mul_assoc, hd, Nat.pow_add]
  ac_rfl

theorem kernel_exact {h k r c b : Nat} (hh : h ≤ 21) (hk : k ≤ 23)
    (hr : r ≤ 51) (hc : c ≤ 22) (ht : h ≤ 7 ∨ k ≤ 7) :
    ((odd 23 / odd h) * (odd 23 / odd k) * b * 2^(1500 + tri h + tri k - (h*k+k+r*c))) *
      2^(h*k+k+r*c) * odd h * odd k = K * b * 2^(tri h) * 2^(tri k) := by
  have hrc := Nat.mul_le_mul hr hc
  have hhk : h*k ≤ 161 := by
    rcases ht with ht | ht
    · exact Nat.mul_le_mul ht hk
    · have := Nat.mul_le_mul hh ht
      omega
  have hp := Nat.pow_sub_mul_pow 2
    (show h*k+k+r*c ≤ 1500 + tri h + tri k by omega)
  have hd := odd_div (show h ≤ 23 by omega)
  have hd' := odd_div hk
  rw [Nat.mul_assoc _ (2^(1500 + tri h + tri k - (h*k+k+r*c))) _, hp, Nat.pow_add,
      Nat.pow_add]
  unfold K
  calc
    _ = (odd 23 / odd h * odd h) * (odd 23 / odd k * odd k) * b *
        2^1500 * 2^(tri h) * 2^(tri k) := by ac_rfl
    _ = _ := by rw [hd, hd']; ac_rfl

theorem bounds {s e p l t : Nat} (hs : s ≤ 1) (he : e ≤ 1)
    (hp : p ≤ 28) (hl : l ≤ p) (ht : t ≤ 7) :
    let h := t + (p - (14+s+e))
    let k := t + (14+s+e-p)
    h ≤ 21 ∧ k ≤ 23 ∧ k+l ≤ 51 ∧ h+e ≤ 22 ∧ (h ≤ 7 ∨ k ≤ 7) := by
  omega

theorem tail_exact :
    tail * 2^64 = 512 * (432 * 2^8 + 81) * scale ∧ 0 < scale := by decide +kernel

theorem summand_exact {s e p l t : Nat} (hs : s ≤ 1) (he : e ≤ 1)
    (hp : p ≤ 28) (hl : l ≤ p) (ht : t ≤ 7) (top : Bool) :
    let h := t + (p - (14+s+e))
    let k := t + (14+s+e-p)
    let r := k+l
    let c := h+e
    let q := 2^(r*c)
    let b := if top then q + (2^k-1)*hit r c else 2^k*q
    summand s e p l t top * 2^(h*k+k+r*c) * odd h * odd k =
      K * b * 2^(tri h) * 2^(tri k) := by
  obtain ⟨hh, hk, hr, hc, hm⟩ := bounds hs he hp hl ht
  exact kernel_exact hh hk hr hc hm

/-- Window for an arbitrary rational ratio a/b in units of 10⁻¹². -/
def window (target a b : Nat) :=
  target * b < a * 10^12 ∧ a * 10^12 < (target+1) * b

/-- Arbitrary rational tail increments bounded by the proposed majorant.
This is a conditional arithmetic implication only. -/
theorem enclosure {s e target : Nat} (valid : bracket s e target)
    (a b d : Nat) (hd : 0 < d) (ha : a ≤ tail*d) (hb : b ≤ tail*d) :
    window target (truncated s e true*d + a) (truncated s e false*d + b) := by
  obtain ⟨lo, hi⟩ := valid
  have l := Nat.mul_lt_mul_of_pos_right lo hd
  have u := Nat.mul_lt_mul_of_pos_right hi hd
  constructor
  · calc
      _ ≤ target * (truncated s e false*d + tail*d) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left hb _)
      _ = target * (truncated s e false + tail) * d := by rw [← Nat.add_mul, Nat.mul_assoc]
      _ < _ := l
      _ = truncated s e true*d * 10^12 := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · calc
      _ ≤ (truncated s e true*d + tail*d) * 10^12 :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_left ha _)
      _ = (truncated s e true + tail) * 10^12 * d := by rw [← Nat.add_mul]; ac_rfl
      _ < _ := u
      _ = (target+1) * (truncated s e false*d) := by rw [Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

theorem separated {x y a b c d : Nat} (h : window x a b) (g : window y c d)
    (hxy : y < x) : c*b < a*d := by
  have hb : 0 < b := by
    have h' := h.2
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.mul_zero] at h'
    omega
  have hd : 0 < d := by
    have h' := g.2
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.mul_zero] at h'
    omega
  apply Nat.lt_of_mul_lt_mul_right (a := 10^12)
  calc
    _ = c*10^12*b := by ac_rfl
    _ < (y+1)*d*b := Nat.mul_lt_mul_of_pos_right g.2 hb
    _ ≤ x*d*b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hxy)
    _ = x*b*d := by ac_rfl
    _ < a*10^12*d := Nat.mul_lt_mul_of_pos_right h.1 hd
    _ = _ := by ac_rfl

theorem even_zero : bracket 0 0 641282638668 := by unfold bracket; decide +kernel
theorem odd_zero : bracket 1 0 640855225347 := by unfold bracket; decide +kernel
theorem even_nonzero : bracket 0 1 644055151948 := by unfold bracket; decide +kernel
theorem odd_nonzero : bracket 1 1 644055151948 := by unfold bracket; decide +kernel

/-- The two zero-square truncations stay strictly separated for all
rational perturbations in the allowed error ranges. -/
theorem parity_gap (a b c d m n : Nat) (hm : 0 < m) (hn : 0 < n)
    (ha : a ≤ tail*m) (hb : b ≤ tail*m) (hc : c ≤ tail*n) (hd : d ≤ tail*n) :
    (truncated 1 0 true*n + c) * (truncated 0 0 false*m + b) <
      (truncated 0 0 true*m + a) * (truncated 1 0 false*n + d) :=
  separated (enclosure even_zero a b m hm ha hb) (enclosure odd_zero c d n hn hc hd)
    (by decide)

end Dicyclic.Bounds

end
section -- MixedBase

/-! Positive series with m = 2d. The offset coordinates are shifted up by six.
The two flag sums p and v range from 0 to 24. For each pair of sums the
intersection variables h and k are determined by t = min(h,k).
All comparisons use integer arithmetic in the kernel. -/
namespace Dicyclic.Mixed
open Dicyclic.Bounds
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 24000

def power (d : Nat) := 380 + (2*d+19)*(2*d+32)
def amplitude (d : Nat) := 2^84 * odd (d+12)
def common (d : Nat) := 2^(power d) * odd 19 * odd 19
def scaleD (d : Nat) := amplitude d * amplitude d * common d

def energy (s i : Nat) := i*i + 30 + 6*s - (11+s)*i

def wt (s d i j : Nat) : Nat :=
  let a := d+j-i
  2^(84 + tri a - (energy s i + energy s j)) * (odd (d+12) / odd a)

def block (s d p v : Nat) : Nat :=
  sigma (p+1) fun i =>
    if i ≤ 12 ∧ p-i ≤ 12 then
      sigma (v+1) fun j =>
        if j ≤ 12 ∧ v-j ≤ 12 ∧ i ≤ d+j ∧ p-i ≤ d+(v-j) then
          wt s d i j * wt s d (p-i) (v-j) else 0
    else 0

def term (s d p v t : Nat) (top : Bool) : Nat :=
  let h := t + (v - (12+s))
  let k := t + (12+s-v)
  let c := h+2*d
  let r := c+12+s-p
  let a := (odd 19 / odd h) * (odd 19 / odd k)
  if top then
    a * (2^(r*c)+(2^k-1)*hit r c) * 2^(power d+tri h+tri k-(h*k+k+r*c))
  else a * 2^(power d+tri h+tri k-h*k)

def series (s d : Nat) (top : Bool) :=
  sigma 25 fun p => sigma 25 fun v =>
    block s d p v * sigma 7 (fun t => term s d p v t top)

def errorD (d : Nat) :=
  512 * (432 * (scaleD d / 2^42) + 81 * (scaleD d / 2^49))

def gap (d : Nat) : Prop :=
  let a := series 0 d true
  let b := series 0 d false + errorD d
  let c := series 1 d true + errorD d
  let f := series 1 d false
  10^6 * (c*b) + 17 * (b*f) < 10^6 * (a*f)

end Dicyclic.Mixed

end
section -- RoundedData

namespace Dicyclic.Rounded
open Dicyclic.Mixed
set_option maxRecDepth 16000
set_option maxHeartbeats 24000000

/-! All numbers in billionths. The third column is evaluated before
rounding either of the first two. Check strict positivity before division. -/
def precise (d lo hi delta : Nat) : Prop :=
  let a := series 0 d true
  let b := series 0 d false + errorD d
  let c := series 1 d true + errorD d
  let f := series 1 d false
  0 < b ∧ 0 < f ∧ c*b ≤ a*f ∧
  10^9*a/b = lo ∧ (10^9*c + f-1)/f = hi ∧ 10^9*(a*f-c*b)/(b*f) = delta

def table : List (Nat × Nat × Nat × Nat) :=
  [(0, 641282638, 640855226, 427412),
   (1, 646801362, 646727776, 73586),
   (2, 651023423, 650988189, 35234),
   (3, 653691968, 653667280, 24688),
   (4, 655206733, 655186036, 20697),
   (5, 656016019, 655997065, 18955),
   (6, 656434619, 656416480, 18140),
   (7, 656647541, 656629796, 17745),
   (8, 656754924, 656737373, 17552),
   (9, 656808849, 656791394, 17455),
   (10, 656835869, 656818462, 17408),
   (11, 656849394, 656832011, 17384),
   (12, 656856161, 656838789, 17372),
   (13, 656859545, 656842179, 17366),
   (14, 656861237, 656843874, 17363),
   (15, 656862083, 656844722, 17361),
   (16, 656862506, 656845146, 17361),
   (17, 656862718, 656845358, 17360),
   (18, 656862823, 656845464, 17360),
   (19, 656862876, 656845517, 17360),
   (20, 656862903, 656845543, 17360),
   (21, 656862916, 656845557, 17360),
   (22, 656862923, 656845563, 17360),
   (23, 656862926, 656845567, 17360),
   (24, 656862927, 656845568, 17360),
   (25, 656862928, 656845569, 17360),
   (26, 656862929, 656845569, 17360),
   (27, 656862929, 656845570, 17360),
   (28, 656862929, 656845570, 17360),
   (29, 656862929, 656845570, 17360),
   (30, 656862929, 656845570, 17360),
   (31, 656862929, 656845570, 17360),
   (32, 656862929, 656845570, 17360)]

end Dicyclic.Rounded

end
section -- Rounded0

namespace Dicyclic.Rounded
open Dicyclic.Mixed
set_option maxRecDepth 16000
set_option maxHeartbeats 24000000

theorem row00 : precise 0 641282638 640855226 427412 := by unfold precise; decide +kernel
theorem row08 : precise 8 656754924 656737373 17552 := by unfold precise; decide +kernel
theorem row16 : precise 16 656862506 656845146 17361 := by unfold precise; decide +kernel
theorem row24 : precise 24 656862927 656845568 17360 := by unfold precise; decide +kernel
theorem row32 : precise 32 656862929 656845570 17360 := by unfold precise; decide +kernel

end Dicyclic.Rounded

end
section -- Rounded1

namespace Dicyclic.Rounded
open Dicyclic.Mixed
set_option maxRecDepth 16000
set_option maxHeartbeats 24000000

theorem row01 : precise 1 646801362 646727776 73586 := by unfold precise; decide +kernel
theorem row09 : precise 9 656808849 656791394 17455 := by unfold precise; decide +kernel
theorem row17 : precise 17 656862718 656845358 17360 := by unfold precise; decide +kernel
theorem row25 : precise 25 656862928 656845569 17360 := by unfold precise; decide +kernel

end Dicyclic.Rounded

end
section -- Rounded2

namespace Dicyclic.Rounded
open Dicyclic.Mixed
set_option maxRecDepth 16000
set_option maxHeartbeats 24000000

theorem row02 : precise 2 651023423 650988189 35234 := by unfold precise; decide +kernel
theorem row10 : precise 10 656835869 656818462 17408 := by unfold precise; decide +kernel
theorem row18 : precise 18 656862823 656845464 17360 := by unfold precise; decide +kernel
theorem row26 : precise 26 656862929 656845569 17360 := by unfold precise; decide +kernel

end Dicyclic.Rounded

end
section -- Rounded3

namespace Dicyclic.Rounded
open Dicyclic.Mixed
set_option maxRecDepth 16000
set_option maxHeartbeats 24000000

theorem row03 : precise 3 653691968 653667280 24688 := by unfold precise; decide +kernel
theorem row11 : precise 11 656849394 656832011 17384 := by unfold precise; decide +kernel
theorem row19 : precise 19 656862876 656845517 17360 := by unfold precise; decide +kernel
theorem row27 : precise 27 656862929 656845570 17360 := by unfold precise; decide +kernel

end Dicyclic.Rounded

end
section -- Rounded4

namespace Dicyclic.Rounded
open Dicyclic.Mixed
set_option maxRecDepth 16000
set_option maxHeartbeats 24000000

theorem row04 : precise 4 655206733 655186036 20697 := by unfold precise; decide +kernel
theorem row12 : precise 12 656856161 656838789 17372 := by unfold precise; decide +kernel
theorem row20 : precise 20 656862903 656845543 17360 := by unfold precise; decide +kernel
theorem row28 : precise 28 656862929 656845570 17360 := by unfold precise; decide +kernel

end Dicyclic.Rounded

end
section -- Rounded5

namespace Dicyclic.Rounded
open Dicyclic.Mixed
set_option maxRecDepth 16000
set_option maxHeartbeats 24000000

theorem row05 : precise 5 656016019 655997065 18955 := by unfold precise; decide +kernel
theorem row13 : precise 13 656859545 656842179 17366 := by unfold precise; decide +kernel
theorem row21 : precise 21 656862916 656845557 17360 := by unfold precise; decide +kernel
theorem row29 : precise 29 656862929 656845570 17360 := by unfold precise; decide +kernel

end Dicyclic.Rounded

end
section -- Rounded6

namespace Dicyclic.Rounded
open Dicyclic.Mixed
set_option maxRecDepth 16000
set_option maxHeartbeats 24000000

theorem row06 : precise 6 656434619 656416480 18140 := by unfold precise; decide +kernel
theorem row14 : precise 14 656861237 656843874 17363 := by unfold precise; decide +kernel
theorem row22 : precise 22 656862923 656845563 17360 := by unfold precise; decide +kernel
theorem row30 : precise 30 656862929 656845570 17360 := by unfold precise; decide +kernel

end Dicyclic.Rounded

end
section -- Rounded7

namespace Dicyclic.Rounded
open Dicyclic.Mixed
set_option maxRecDepth 16000
set_option maxHeartbeats 24000000

theorem row07 : precise 7 656647541 656629796 17745 := by unfold precise; decide +kernel
theorem row15 : precise 15 656862083 656844722 17361 := by unfold precise; decide +kernel
theorem row23 : precise 23 656862926 656845567 17360 := by unfold precise; decide +kernel
theorem row31 : precise 31 656862929 656845570 17360 := by unfold precise; decide +kernel

end Dicyclic.Rounded

end
section -- Rounded

namespace Dicyclic.Rounded
open Dicyclic.Mixed
set_option maxRecDepth 16000
set_option maxHeartbeats 24000000

theorem entire {d lo hi delta : Nat} (h : (d,lo,hi,delta) ∈ table) :
    precise d lo hi delta := by
  simp only [table,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact row00
  · cases h; exact row01
  · cases h; exact row02
  · cases h; exact row03
  · cases h; exact row04
  · cases h; exact row05
  · cases h; exact row06
  · cases h; exact row07
  · cases h; exact row08
  · cases h; exact row09
  · cases h; exact row10
  · cases h; exact row11
  · cases h; exact row12
  · cases h; exact row13
  · cases h; exact row14
  · cases h; exact row15
  · cases h; exact row16
  · cases h; exact row17
  · cases h; exact row18
  · cases h; exact row19
  · cases h; exact row20
  · cases h; exact row21
  · cases h; exact row22
  · cases h; exact row23
  · cases h; exact row24
  · cases h; exact row25
  · cases h; exact row26
  · cases h; exact row27
  · cases h; exact row28
  · cases h; exact row29
  · cases h; exact row30
  · cases h; exact row31
  · cases h; exact row32

theorem extent : table.map Prod.fst = List.range 33 := by decide +kernel

def gaps := table.map fun v => v.2.2.2

theorem minimum : gaps.min? = some 17360 := by decide +kernel

theorem displayed :
    (([0,1,2,4,8,16,32] : List Nat).map fun d => gaps[d]?.getD 0) =
    [427412,73586,35234,20697,17552,17361,17360] := by decide +kernel

end Dicyclic.Rounded

end
