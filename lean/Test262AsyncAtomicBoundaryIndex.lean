import Test262AtomicViewsBoundary
import Test262AtomicImmediateReply

/-!
ECMA-262 2025 ValidateAtomicAccess, ToIndex and ToPrimitive for two accesses to one fixed view. The generated object persists between the store and the subsequent wait.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicBoundary
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicViews (Generator Shape span History Instruction Boundary Accessed memory)
open Objects.TypedArrays (Element Witness)
open TypedArrayResize (format)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Step Reply Record Serial Transfer)
open AtomicImmediate (Answer)

def element (big : Bool) : Element := if big then .bigInt64 else .int32

def physical (big : Bool) : Witness :=
  ⟨2,⟨element big,0,32,some 20⟩,.live (if big then 2048 else 1024)⟩

def literal (big : Bool) (n : Int) : Scalar := if big then .big n else .number n

theorem bounds (big : Bool) :
    (physical big).length = some 20 ∧ 32 % (element big).bytes = 0 ∧
      32 + 20*(element big).bytes ≤ (if big then 2048 else 1024) := by
  cases big <;> exact ⟨rfl,rfl,by decide⟩

def reaches (big : Bool) (n : Number) (i : Nat) (op : AtomicAccess.Op) : Prop :=
  AtomicAccess.access op ⟨some (physical big),true⟩ (AtomicViews.indexOf n) () =
    (.ok ⟨physical big,i,i*(element big).bytes+32⟩,())

theorem reached (big : Bool) (index : AtomicAccess.numberIndex n = .ok i) (ok : i < 20) :
    reaches big n i .store ∧ reaches big n i .waitAsync := by
  constructor <;> apply AtomicAccess.reached_iff.mpr <;>
    exact ⟨⟨physical big,20⟩,i,AtomicAccess.checked_iff.mpr
      ⟨rfl,(bounds big).1,by cases big <;> rfl,fun _ => rfl⟩,
      by rw [AtomicViews.indexOf,index],ok,rfl⟩

theorem two_indices (big : Bool) (g : Generator) :
    ∃ n, g.raw = some n ∧ AtomicAccess.numberIndex n = .ok g.index ∧
      reaches big n g.index .store ∧ reaches big n g.index .waitAsync := by
  have found := g.indexed
  cases raw : g.raw <;> rw [raw] at found
  · cases found
  have actual := Option.some.inj found
  exact ⟨_,rfl,actual,reached big actual g.bound⟩

theorem at_zero (big : Bool) : reaches big .posZero 0 .waitAsync :=
  (reached big (AtomicViews.literal_index (show 0 < 20 by decide)) (by decide)).2

def hooks : Shape → Option (List AtomicNotify.Event) := fun s => do
  let (stored,first) ← AtomicViews.converted s
  let .ok 0 := AtomicAccess.numberIndex stored | none
  let (read,second) ← AtomicViews.converted s
  let .ok 0 := AtomicAccess.numberIndex read | none
  pure (first ++ second)

theorem valueOf_twice :
    hooks .callFirst = some [.exotic,.valueOf,AtomicViews.call,
      .exotic,.valueOf,AtomicViews.call] := by kernel_rfl

theorem fallback_twice :
    hooks .callSecond = some [.exotic,.valueOf,.toString,AtomicViews.call,
      .exotic,.valueOf,.toString,AtomicViews.call] := by kernel_rfl

theorem signed_zero :
    Generator.negativeZero.raw = some .negZero ∧
    Generator.minusText.raw = some .negZero ∧
    AtomicAccess.numberIndex .negZero = .ok 0 := by
  exact ⟨by kernel_rfl,by kernel_rfl,rfl⟩

end JsProof.Test262.AsyncAtomicBoundary
