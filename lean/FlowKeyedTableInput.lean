import FlowKeyedTableValues
import FlowLinearOptional
import FlowLinearQuery

/-!
Materialize inner pair arrays before the outer array. On a valid
nullish argument the constructor skips allocation of an iterable.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedTableComposition
open Values Objects Flow.Linear KeyedTable
open GeneratorMeta (V key flag num)
open Keyed (Method)
open KeyedGate (Trace)
variable {s t : KeyedTable.State} {i : ObjectId} {v : V} {out : Reply} {args : List V}
  {b : Brand} {target : Target} {m : Method} {c : Call} {e : KeyedTable.Expr}
  {xs ys : List Command} {p : KeyedTable.Program} {strict : Bool}


def entryInput : Item → Plan V
  | .atom leaf => atom leaf
  | .array leaves => (gather atom leaves).bind literalArray

theorem item_eq (s : KeyedTable.State) (x : Item) : effect (entryInput x) s = item s x := by
  cases x with
  | atom leaf => exact atom_eq ..
  | array leaves =>
    rw [entryInput,Flow.Linear.sequence,gather_eq atom_eq,item]
    apply continue_eq
    rintro ⟨vs,t⟩
    exact literal_eq ..

def source : Initial → Plan Source
  | .omit => .done .omit
  | .nullish d =>
    Flow.Linear.require (d = .null ∨ d = .undef) (.done (.nullish d))
  | .array entries =>
    (gather entryInput entries).bind fun vs =>
    (literalArray vs).bind fun
      | .object id => .done (.iterable id vs.length)
      | _ => .blocked "invalid iterable"

theorem source_eq (s : KeyedTable.State) (x : Initial) :
    effect (source x) s = input s x := by
  cases x with
  | «omit» => rfl
  | nullish d => rw [source,Flow.Linear.require,input];split <;> rfl
  | array entries =>
    rw [source,Flow.Linear.sequence,gather_eq item_eq,input]
    apply continue_eq
    rintro ⟨vs,t⟩
    dsimp only
    rw [Flow.Linear.sequence,literal_eq]
    apply continue_eq
    rintro ⟨v,u⟩
    cases v <;> rfl

def expect (h : ObjectBox.World) (i : ObjectId) (k : Key) (v : V) : Query.Op Unit :=
  fetch (ObjectBox.read h i k) fun w => insist (decide (w = v)) (.done ())

theorem expect_eq (h : ObjectBox.World) (i : ObjectId) (k : Key) (v : V) :
    Query.eval (expect h i k v) = verifyRead h i k v := by
  rw [expect,Query.lookup,verifyRead]
  apply continue_eq
  intro w
  rw [Query.test]
  cases decide (w = v) <;> rfl

def readAll (h : ObjectBox.World) (i : ObjectId) (start : Nat) : Nat → Query.Op (List V)
  | 0 => .done []
  | n+1 =>
    fetch (ObjectBox.read h i (Assign.indexKey start)) fun v =>
    (readAll h i (start+1) n).bind fun vs => .done (v::vs)

theorem readAll_eq (h : ObjectBox.World) (i : ObjectId) (start n : Nat) :
    Query.eval (readAll h i start n) = stream h i start n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [readAll,Query.lookup,stream]
    apply continue_eq
    intro v
    rw [Query.bind,ih];rfl

theorem readAll_iff {h : ObjectBox.World} {start n : Nat} :
    Trace (readAll h i start n) () args () ↔ Reads h i start n args := by
  rw [Trace,Query.trace,readAll_eq,stream_iff]

end JsProof.Test262.KeyedTableComposition
