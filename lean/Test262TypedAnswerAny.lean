import Test262TypedAnswerAnyRead

/-!
The outer dense traversal preserves the pair objects. Each entry has
a concrete identity and two ordinary data properties. The inner runs
reuse the same typed source for both seeds at every row.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedAnswerAny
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
open ArrayCallback.Dense.Table (atRow refs row_at predicate)



def encode (x : Item) := buffer none [x.value,.primitive (.text x.caption)]
def noCall : Calls Unit := fun _ _ _ h => (.typeError,h)
def Program.heap (p : Program) : Heap Unit := ArrayCallback.Dense.Table.heap encode p.table {} {}

def accepts (xs : Column) (m : Method) (x : Item) :=
  (x.trial m false).accepts xs && (x.trial m true).accepts xs

theorem selected {xs : Column} {m : Method} {rows : List Item}
    (yes : (tasks m rows).all (Trial.accepts xs) = true) : rows.all (accepts xs m) = true := by
  induction rows with
  | nil => rfl
  | cons x rest ih =>
    rw [tasks,List.all_cons,List.all_cons,Bool.and_eq_true,Bool.and_eq_true] at yes
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨yes.1,yes.2.1⟩,ih yes.2.2⟩

structure Visible (p : Program) (i : Nat) (x : Item) : Prop where
  object : p.heap.node (5+i) = some (encode x)
  outer : Arrays.slot ((refs 5 p.table).map some) i = some (.object (5+i))
  first : Get noCall p.heap (5+i) (Assign.indexKey 0) (.object (5+i)) 1
    (.normal x.value,p.heap)
  second : Get noCall p.heap (5+i) (Assign.indexKey 1) (.object (5+i)) 1
    (.normal (.primitive (.text x.caption)),p.heap)

theorem visible {p : Program} {i : Nat} {x : Item} (hit : atRow p.table i = some x) :
    Visible p i x := by
  have node : p.heap.node (5+i) = some (encode x) := row_at hit encode {} {}
  exact ⟨node,ArrayCallback.Dense.Table.refs_slot hit 5,
    ⟨_,.own node rfl,.data (w:=true) (e:=true) (c:=true)⟩,
    ⟨_,.own node rfl,.data (w:=true) (e:=true) (c:=true)⟩⟩

structure Passed (p : Program) : Prop where
  folds : p.fold.folds = true
  reserved : 5 + p.table.length ≤ TypedAnswer.base
  outer : ArrayCallback.Dense.Table.Done encode p.table {} {} noCall
    (accepts (p.sample.cells p.family) p.fold)
  items : ∀ i x, atRow p.table i = some x → Visible p i x
  typed : TypedAnswer.Passed p.core

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨folded,short⟩,runs⟩ := ok
  have core := TypedAnswer.verified runs
  have batch : p.batch.valid p.family = true :=
    (checked_all _ _).mp (Bool.and_eq_true_iff.mp runs).2 p.batch (.head _)
  have trials : (tasks p.fold p.table).all (Trial.accepts (p.sample.cells p.family)) = true :=
    (Bool.and_eq_true_iff.mp batch).2
  exact ⟨folded,Nat.le_trans (Nat.add_le_add_left short 5) (by decide),
    ArrayCallback.Dense.Table.visits encode {} {} noCall (Nat.le_trans short (by decide)) (selected trials),
    fun _ _ hit => visible hit,core⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedAnswerAny
