import ObjectIntlLunarCycleWalk
import Test262CompoundNumbers
import NumberOrder

/-!
The en-u-ca-chinese data assumption specifies only the order of four
part types. No year, month, UTC instant or rendered string is fixed. The
two counters use Number addition and a numeric greater-than comparison.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LunarCycle
open Values (Text)
open Options (ascii)
open NumberSpan (Item refs textValue render)
open TemporalWall (part heap)

open Values (Number)
open Test262.Compound.ArithmeticNumber (sum)
set_option exponentiation.threshold 4096

def english (a b c d : Text) :=
  [part .shared "relatedYear" a,part .shared "literal" b,
   part .shared "yearName" c,part .shared "literal" d]

def plusOneWhen (n : Number) (key : String) (p : Item) :=
  sum n (Number.ofNat (if p.kind = ascii key then 1 else 0))

def count (a b : Number) : List Item → Option (Number × Number)
  | [] => some (a,b)
  | p::ps => do
    let left ← plusOneWhen a "relatedYear" p
    let right ← plusOneWhen b "yearName" p
    count left right ps

def zero := Number.ofNat 0
def one := Number.ofNat 1

structure Both (xs : List Item) : Prop where
  walk : Walk xs
  total : count zero zero xs = some (one,one)
  positive : one.gt zero = true

theorem counted (a b c d) : Both (english a b c d) := by
  refine ⟨walk (by change 4 ≤ Arrays.maxLength;decide),?_,by kernel_rfl⟩
  have base : count zero zero (english [] [] [] []) = some (one,one) := by kernel_rfl
  exact base

def Counts : Prop :=
  DateAccess.Visited options ∧ ∀ n : Dates.CallNow.Reading, Received n.milliseconds ∧
    ∀ a b c d, Both (english a b c d)

theorem counts : Counts :=
  ⟨DateAccess.visited _,fun n => ⟨received n.valid,counted⟩⟩

end JsProof.Objects.Intl.LunarCycle
