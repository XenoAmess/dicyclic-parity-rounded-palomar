module

public import Std

@[expose] public section
instance (priority := high) Dicyclic.nonzero4 : NeZero 4 := ⟨Nat.succ_ne_zero 3⟩
instance (priority := high) Dicyclic.nonzero2 : NeZero 2 := ⟨Nat.succ_ne_zero 1⟩
namespace Dicyclic.Bounds
def sigma : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => sigma n f + f n
def odd : Nat → Nat
  | 0 => 1
  | n+1 => odd n * (2^(n+1)-1)
def tri (n : Nat) := n*(n+1)/2
def hit : Nat → Nat → Nat
  | 0, _ => 0
  | _+1, 0 => 0
  | r+1, c+1 => hit (r+1) c + 2^((r+1)*c) + (2^(r+1)-2)*2^c*hit r c
termination_by structural _ c => c
private def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, f => allBelow n f && f n
end Dicyclic.Bounds
namespace Dicyclic.Mixed
open Dicyclic.Bounds
def power (d : Nat) := 380 + (2*d+19)*(2*d+32)
def amplitude (d : Nat) := 2^84 * odd (d+12)
def common (d : Nat) := 2^(power d) * odd 19 * odd 19
def scaleD (d : Nat) := amplitude d * amplitude d * common d
def energy (s i : Nat) := i*i + 30 + 6*s - (11+s)*i
def wt (s d i j : Nat) : Nat :=
  let a := d+j-i
  2^(84 + tri a - (energy s i + energy s j)) * (odd (d+12) / odd a)
def block (s d p v : Nat) : Nat := sigma (p+1) fun i => if i ≤ 12 ∧ p-i ≤ 12 then sigma (v+1) fun j => if j ≤ 12 ∧ v-j ≤ 12 ∧ i ≤ d+j ∧ p-i ≤ d+(v-j) then wt s d i j * wt s d (p-i) (v-j) else 0 else 0
def term (s d p v t : Nat) (top : Bool) : Nat :=
  let h := t + (v - (12+s))
  let k := t + (12+s-v)
  let c := h+2*d
  let r := c+12+s-p
  let a := (odd 19 / odd h) * (odd 19 / odd k)
  if top then
    a * (2^(r*c)+(2^k-1)*hit r c) * 2^(power d+tri h+tri k-(h*k+k+r*c))
  else a * 2^(power d+tri h+tri k-h*k)
def series (s d : Nat) (top : Bool) := sigma 25 fun p => sigma 25 fun v => block s d p v * sigma 7 (fun t => term s d p v t top)
def errorD (d : Nat) := 512 * (432 * (scaleD d / 2^42) + 81 * (scaleD d / 2^49))
end Dicyclic.Mixed
namespace Dicyclic.Rounded
open Dicyclic.Mixed
def precise (d lo hi delta : Nat) : Prop :=
  let a := series 0 d true
  let b := series 0 d false + errorD d
  let c := series 1 d true + errorD d
  let f := series 1 d false
  0 < b ∧ 0 < f ∧ c*b ≤ a*f ∧
  10^9*a/b = lo ∧ (10^9*c + f-1)/f = hi ∧ 10^9*(a*f-c*b)/(b*f) = delta
def table : List (Nat × Nat × Nat × Nat) := [(0, 641282638, 640855226, 427412), (1, 646801362, 646727776, 73586), (2, 651023423, 650988189, 35234), (3, 653691968, 653667280, 24688), (4, 655206733, 655186036, 20697), (5, 656016019, 655997065, 18955), (6, 656434619, 656416480, 18140), (7, 656647541, 656629796, 17745), (8, 656754924, 656737373, 17552), (9, 656808849, 656791394, 17455), (10, 656835869, 656818462, 17408), (11, 656849394, 656832011, 17384), (12, 656856161, 656838789, 17372), (13, 656859545, 656842179, 17366), (14, 656861237, 656843874, 17363), (15, 656862083, 656844722, 17361), (16, 656862506, 656845146, 17361), (17, 656862718, 656845358, 17360), (18, 656862823, 656845464, 17360), (19, 656862876, 656845517, 17360), (20, 656862903, 656845543, 17360), (21, 656862916, 656845557, 17360), (22, 656862923, 656845563, 17360), (23, 656862926, 656845567, 17360), (24, 656862927, 656845568, 17360), (25, 656862928, 656845569, 17360), (26, 656862929, 656845569, 17360), (27, 656862929, 656845570, 17360), (28, 656862929, 656845570, 17360), (29, 656862929, 656845570, 17360), (30, 656862929, 656845570, 17360), (31, 656862929, 656845570, 17360), (32, 656862929, 656845570, 17360)]
end Dicyclic.Rounded
namespace Dicyclic.Rounded
open Dicyclic.Mixed
theorem row00 : precise 0 641282638 640855226 427412 := by sorry
theorem row08 : precise 8 656754924 656737373 17552 := by sorry
theorem row16 : precise 16 656862506 656845146 17361 := by sorry
theorem row24 : precise 24 656862927 656845568 17360 := by sorry
theorem row32 : precise 32 656862929 656845570 17360 := by sorry
end Dicyclic.Rounded
namespace Dicyclic.Rounded
open Dicyclic.Mixed
theorem row01 : precise 1 646801362 646727776 73586 := by sorry
theorem row09 : precise 9 656808849 656791394 17455 := by sorry
theorem row17 : precise 17 656862718 656845358 17360 := by sorry
theorem row25 : precise 25 656862928 656845569 17360 := by sorry
end Dicyclic.Rounded
namespace Dicyclic.Rounded
open Dicyclic.Mixed
theorem row02 : precise 2 651023423 650988189 35234 := by sorry
theorem row10 : precise 10 656835869 656818462 17408 := by sorry
theorem row18 : precise 18 656862823 656845464 17360 := by sorry
theorem row26 : precise 26 656862929 656845569 17360 := by sorry
end Dicyclic.Rounded
namespace Dicyclic.Rounded
open Dicyclic.Mixed
theorem row03 : precise 3 653691968 653667280 24688 := by sorry
theorem row11 : precise 11 656849394 656832011 17384 := by sorry
theorem row19 : precise 19 656862876 656845517 17360 := by sorry
theorem row27 : precise 27 656862929 656845570 17360 := by sorry
end Dicyclic.Rounded
namespace Dicyclic.Rounded
open Dicyclic.Mixed
theorem row04 : precise 4 655206733 655186036 20697 := by sorry
theorem row12 : precise 12 656856161 656838789 17372 := by sorry
theorem row20 : precise 20 656862903 656845543 17360 := by sorry
theorem row28 : precise 28 656862929 656845570 17360 := by sorry
end Dicyclic.Rounded
namespace Dicyclic.Rounded
open Dicyclic.Mixed
theorem row05 : precise 5 656016019 655997065 18955 := by sorry
theorem row13 : precise 13 656859545 656842179 17366 := by sorry
theorem row21 : precise 21 656862916 656845557 17360 := by sorry
theorem row29 : precise 29 656862929 656845570 17360 := by sorry
end Dicyclic.Rounded
namespace Dicyclic.Rounded
open Dicyclic.Mixed
theorem row06 : precise 6 656434619 656416480 18140 := by sorry
theorem row14 : precise 14 656861237 656843874 17363 := by sorry
theorem row22 : precise 22 656862923 656845563 17360 := by sorry
theorem row30 : precise 30 656862929 656845570 17360 := by sorry
end Dicyclic.Rounded
namespace Dicyclic.Rounded
open Dicyclic.Mixed
theorem row07 : precise 7 656647541 656629796 17745 := by sorry
theorem row15 : precise 15 656862083 656844722 17361 := by sorry
theorem row23 : precise 23 656862926 656845567 17360 := by sorry
theorem row31 : precise 31 656862929 656845570 17360 := by sorry
end Dicyclic.Rounded
namespace Dicyclic.Rounded
open Dicyclic.Mixed
theorem entire {d lo hi delta : Nat} (h : (d,lo,hi,delta) ∈ table) : precise d lo hi delta := by sorry
theorem extent : table.map Prod.fst = List.range 33 := by sorry
def gaps := table.map fun v => v.2.2.2
theorem minimum : gaps.min? = some 17360 := by sorry
theorem displayed : (([0,1,2,4,8,16,32] : List Nat).map fun d => gaps[d]?.getD 0) = [427412,73586,35234,20697,17552,17361,17360] := by sorry
end Dicyclic.Rounded
