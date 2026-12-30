import Test262IntlDateKindConvert
import ObjectArrayJoinDense
import Test262CompoundNumbers
import NumberOrder

/-!
The seven-element for loop checks the exact valueOf count before, between and after the two throws. The indexed reads come from the dense literal. Arithmetic is checked with binary64 operations, including prefix increment and both callCount updates.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateKind
open Values Objects


open Temporal (Family)
open Intl.DateKind (receiver)
open Compound.ArithmeticNumber (sum product)
open Assign (lengthKey indexKey)

namespace Counter
def objects := Scenario.count.order
def source := ArrayJoin.Dense.array receiver objects
def state (parts : Bool) (c : Nat) := ((heap parts c).allocate source).2

def ReadAt (parts : Bool) (c i : Nat) (k : Key) (v : Objects.Value) :=
  ∀ call, Get call (state parts c) 25 k (.object 25) i (.normal v,state parts c)

theorem materialized : Arrays.literal none (objects.map (fun f => some (receiver f))) =
    some source := by kernel_rfl

theorem length (parts c) : ReadAt parts c 1 lengthKey (.primitive (.number (.ofNat 7))) :=
  fun _ => get_iff.mpr rfl

def Pull (parts : Bool) (i : Nat) (f : Family) :=
  ReadAt parts (i*2) 1 (indexKey i) (receiver f)

theorem pull {i f} (parts) (hit : ArrayJoin.item objects i = some f) : Pull parts i f := by
  intro call
  have stored : (state parts (i*2)).node 25 = some source := rfl
  exact ⟨_,.own stored (ArrayJoin.Dense.property receiver (by decide) hit),.data⟩

def arithmetic (i : Nat) :=
  let a := Number.ofNat i
  let c := Number.ofNat (i*2)
  let one := Number.ofNat 1
  let two := Number.ofNat 2
  decide (a.lessThan (.ofNat 7) = some true) &&
    decide (product a two = some c) &&
    decide (sum c one = some (.ofNat (i*2+1))) &&
    decide (sum c two = some (.ofNat (i*2+2))) &&
    decide (sum (.ofNat (i*2+1)) one = some (.ofNat (i*2+2))) &&
    decide (sum a one = some (.ofNat (i+1)))

structure Equations (i : Nat) : Prop where
  live : (Number.ofNat i).lessThan (.ofNat 7) = some true
  before : product (.ofNat i) (.ofNat 2) = some (.ofNat (i*2))
  first : sum (.ofNat (i*2)) (.ofNat 1) = some (.ofNat (i*2+1))
  after : sum (.ofNat (i*2)) (.ofNat 2) = some (.ofNat (i*2+2))
  second : sum (.ofNat (i*2+1)) (.ofNat 1) = some (.ofNat (i*2+2))
  increment : sum (.ofNat i) (.ofNat 1) = some (.ofNat (i+1))

theorem checked {i} (ok : arithmetic i = true) : Equations i := by
  dsimp only [arithmetic] at ok
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := ok
  exact ⟨of_decide_eq_true a,of_decide_eq_true b,of_decide_eq_true c,
    of_decide_eq_true d,of_decide_eq_true e,of_decide_eq_true f⟩

structure Step (parts : Bool) (i : Nat) (f : Family) : Prop where
  number : Equations i
  length : ReadAt parts (i*2) 1 lengthKey (.primitive (.number (.ofNat 7)))
  read : Pull parts i f
  left : Counts parts (i*2)
  incremented : Rejected parts 0 (i*2) user (receiver f) (i*2+1)
  right : Counts parts (i*2+1)
  incrementedAgain : Rejected parts 0 (i*2+1) (receiver f) user (i*2+2)

theorem step (parts i f) (computed : arithmetic i = true)
    (hit : ArrayJoin.item objects i = some f) (ok : f ≠ .duration) : Step parts i f :=
  ⟨checked computed,length parts _,pull parts hit,counts ..,afterUser ok _,counts ..,beforeUser ok _⟩

inductive Series (parts : Bool) : Nat → Nat → List Family → Prop where
  | stop : ReadAt parts 14 1 lengthKey (.primitive (.number (.ofNat 7))) →
      (Number.ofNat 7).lessThan (.ofNat 7) = some false → Series parts 7 14 []
  | next : Step parts i f → Series parts (i+1) (i*2+2) fs → Series parts i (i*2) (f::fs)

theorem complete (p : Bool) : Series p 0 0 objects :=
  .next (step p 0 .date (by kernel_rfl) rfl (by decide)) <|
  .next (step p 1 .dateTime (by kernel_rfl) rfl (by decide)) <|
  .next (step p 2 .time (by kernel_rfl) rfl (by decide)) <|
  .next (step p 3 .yearMonth (by kernel_rfl) rfl (by decide)) <|
  .next (step p 4 .monthDay (by kernel_rfl) rfl (by decide)) <|
  .next (step p 5 .zonedDateTime (by kernel_rfl) rfl (by decide)) <|
  .next (step p 6 .instant (by kernel_rfl) rfl (by decide)) <|
  .stop (length p 14) (by kernel_rfl)

end Counter
end JsProof.Test262.IntlDateKind
