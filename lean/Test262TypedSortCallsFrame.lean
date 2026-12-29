import Test262TypedSortCallsSyntax
import ObjectArguments
import ObjectArrayEnds
import Test262TypedCallbackTrace
import Test262ArrayStep

/-!
Per-comparison frame of the zero-formal callback. Neither strict nor
sloppy arguments objects have mapped indices when there are no formals.
The pair retained by calls.push contains the actual receiver binding and
the arguments object. The two assertion slots are independent.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortCalls
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open ByteConversions (Column)
open TypedArrays.Order (Query Allowed)
open TypedArrays.Order.Abort (issue)

open Assign (indexKey lengthKey)
open TypedCallback (globalId noBox)

def thisValue (strict : Bool) := TypedCallback.Val.implicitThis.run strict

def args (q : Query) := Arguments.visible 0 (issue q).args

def Test.Matches (t : Test) (q : Query) :=
  (args q).own (indexKey t.slot) = some (.fresh (.primitive t.expected))

def pairId (i : Nat) := globalId+1+2*i
def argumentId (i : Nat) := pairId i + 1
def pair (strict : Bool) (i : Nat) :=
  Arrays.build (some 1) 2 [some (thisValue strict),some (.object (argumentId i))]

def bound (strict : Bool) (received : V) :=
  ∀ h, ArrayCallback.BindsThis noBox globalId h strict received (thisValue strict) h

structure Observed (strict : Bool) (x y : Test) (i : Nat) (q : Query) : Prop where
  invoked : (issue q).receiver = .undef ∧ (issue q).args = [q.1,q.2]
  directThis : bound strict .undef
  compareThis : bound strict (issue q).receiver
  first : (pair strict i).own (indexKey 0) = some (.fresh (thisValue strict))
  second : (pair strict i).own (indexKey 1) = some (.fresh (.object (argumentId i)))
  length : (args q).own lengthKey = some (Arguments.size 2)
  left : (args q).own (indexKey 0) = some (.fresh q.1)
  right : (args q).own (indexKey 1) = some (.fresh q.2)
  checkX : x.Matches q
  checkY : y.Matches q

theorem fresh_pair {i j} (lt : i < j) : argumentId i < pairId j := by
  have hi := Nat.mul_le_mul_left 2 lt
  rw [Nat.mul_succ] at hi
  exact Nat.le_trans (Nat.le_of_eq (Nat.add_assoc (globalId+1) (2*i) 2))
    (Nat.add_le_add_left hi _)

theorem argument (q : Query) (j : Nat) (lt : j < 2) :
    (args q).own (indexKey j) = (Arguments.atIndex (issue q).args j).map Descriptor.fresh :=
  Arguments.initial_index _ _ _ (show 2 ≤ Arrays.maxLength from by decide)
    (Nat.lt_of_lt_of_le lt (by decide))

theorem Test.matched {q : Query} {t : Test}
    (first : ∃ d, q.1 = .primitive d ∧ t.accepts d = true)
    (second : ∃ d, q.2 = .primitive d ∧ t.accepts d = true) : t.Matches q := by
  obtain ⟨u,h,one⟩ := first
  obtain ⟨v,k,two⟩ := second
  obtain ⟨limit,left⟩ := of_decide_eq_true one
  have right := (of_decide_eq_true two).2
  rw [Test.Matches,argument q _ limit]
  cases eq : t.slot with
  | zero => exact congrArg (fun z => some (Descriptor.fresh z)) (h.trans (congrArg Objects.Value.primitive left.symm))
  | succ n =>
    cases n with
    | zero => exact congrArg (fun z => some (Descriptor.fresh z)) (k.trans (congrArg Objects.Value.primitive right.symm))
    | succ n =>
      rw [eq] at limit
      exact False.elim (Nat.not_lt_of_le (Nat.le_add_left 2 n) limit)

theorem observed {q : Query} {x y : Test} (strict : Bool) (i : Nat)
    (left : x.Matches q) (right : y.Matches q) : Observed strict x y i q := by
  exact ⟨⟨rfl,rfl⟩,TypedCallback.implicit strict,TypedCallback.implicit strict,rfl,rfl,
    Arguments.initial_length _ _,argument q _ (by decide),argument q _ (by decide),left,right⟩

def returnKey : Option Number := do
  let n ← ArrayScripts.primitiveNumber .undef
  return if n.isNaN then .ofNat 0 else n

theorem callback_ties : ArrayScripts.primitiveNumber .undef = some .nan ∧
    returnKey = some (.ofNat 0) := ⟨rfl,rfl⟩
end JsProof.Test262.TypedSortCalls
