import Test262TypedAnswerBoolRead
import ObjectArrayDenseTrace
import ObjectArrayUnshiftEmpty

/-!
The outer calls run on an ordinary dense array. The special length-only program performs an actual unshift() and reads an inherited typed-array length after the last callback.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedAnswerBool
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding same raises finish method family)
open TypedArrayStates (Layout target targetId bufferId callbackId)
open TypedArrayBrands (Entry resolve enter)
open TypedSpan (Every every)
open TypedCtorNew (Source Made)
open TypedArrays.Callback (Plan Traversal)
open ArrayCallback (Method Invocation Trail Event)

open TypedAnswer (Batch Trial Body Seed)
open ArrayCallback.Dense (buffer)

open ArrayCallback.Dense (events request ops executes)
open ArrayEnds.Unchanged (Returned returns)

def noCall : Calls Unit := fun _ _ _ h => (.typeError,h)
def Program.outer (p : Program) : Heap Unit := ⟨[buffer none p.rows,{}],()⟩

def Program.accept (p : Program) (x : V) :=
  (p.trial x).accepts (p.batch.seed.cells p.family)

theorem accepts {p : Program} {xs : List V}
    (all : (xs.map p.trial).all (Trial.accepts (p.batch.seed.cells p.family)) = true) :
    xs.all p.accept = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.all_cons,Bool.and_eq_true] at all
    exact Bool.and_eq_true_iff.mpr ⟨all.1,ih all.2⟩

structure LengthReads (p : Program) : Prop where
  input : p.n = p.rows.length
  count : p.count = p.n
  before : (ArrayCallback.Dense.base noCall).get p.outer 0 Assign.lengthKey =
    some (.normal (ArrayCallback.indexValue p.n),p.outer)
  unshift : Returned noCall p.outer 0 p.rows.length
  returns : ∀ i args, (p.trial .undef).body.answer i args =
    some (ArrayEnds.insert 0 p.rows.length 0 []).answer
  after : ∀ e f le mem, Made (.count p.n) e f le mem →
    let q := ((Source.count p.n).sample e).request
    TypedCtorNew.Access (q.layout e f) (q.capacity e) .length (TypedArrayBrands.number p.count)

structure Passed (p : Program) : Prop where
  typed : TypedAnswer.Passed p.core
  each : p.shape ≠ .unchanged →
    ArrayCallback.Executes (ops noCall 1 p.accept) p.outer (request 0 1)
      ⟨.normal .undef,p.outer,events 0 1 0 p.rows⟩
  exact : p.shape = .unchanged → LengthReads p

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨short,known⟩,ran⟩ := ok
  have bound : p.rows.length ≤ Arrays.maxLength := Nat.le_trans short (by decide)
  have node : p.outer.node 0 = some (buffer none p.rows) := rfl
  have slot : (buffer none p.rows).own Assign.lengthKey =
      some (Arrays.lengthDesc p.rows.length true) := rfl
  refine ⟨TypedAnswer.verified ran,?_,?_⟩
  · intro ne
    have b : p.batch.valid p.family = true :=
      (checked_all _ _).mp (Bool.and_eq_true_iff.mp ran).2 p.batch (.head _)
    have all : p.batch.calls.all (Trial.accepts (p.batch.seed.cells p.family)) = true :=
      (Bool.and_eq_true_iff.mp b).2
    have calls : p.batch.calls = p.rows.map p.trial := by
      dsimp only [Program.batch]
      rw [ite_eq_right ne]
    rw [calls] at all
    exact executes noCall 1 node bound (accepts all)
  · intro shape
    obtain ⟨n,c⟩ := known shape
    refine ⟨n,c,?_,returns noCall node slot bound,?_,?_⟩
    · rw [n]
      exact (ArrayCallback.Dense.data noCall node slot).2
    · intro i args
      dsimp only [Program.trial]
      rw [shape]
      rfl
    · intro e f le mem made
      rw [c]
      exact made.getters.1

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedAnswerBool
