import FlowKeyedSetLoop
import FlowKeyedRecordFields
import FlowKeyedTableResolve
import Test262KeyedCombine

/-!
GetSetRecord for Set or Map arguments reads a genuine size
accessor and checks both method identities. The table to inspect
and the native protocol are recovered from the current state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedCombineComposition
open Values Objects Flow.Linear KeyedCombine
open GeneratorMeta (V key flag num)
open ObjectBox (World)
open KeyedGate (Trace)
open KeyedSet (Enough)
variable {s t : KeyedCombine.State} {i j : ObjectId} {v : V} {n : Native}
  {c : Call} {e : KeyedCombine.Expr} {fuel : Nat} {cmd : Cmd}
  {xs ys : List Cmd} {p : KeyedCombine.Program} {strict helpers : Bool}


abbrev Plan := Code KeyedCombine.State

def size (s : KeyedCombine.State) (i : ObjectId) : Query.Op V :=
  fetch (s.table i) fun table =>
    insist (decide (Keyed.size table.entries < 2^53)) <|
    (KeyedTableComposition.method s i table.kind .size).bind fun _ =>
    (isolate table.entries (KeyedMethods.method s.reg table.kind i .size)).bind fun
      | (.normal v,_) => .done v
      | _ => .blocked "size getter failed"

theorem size_eq (s : KeyedCombine.State) (i : ObjectId) :
    Query.eval (size s i) = sizeRead s i := by
  rw [size,Query.lookup,sizeRead]
  apply continue_eq
  intro table
  rw [Query.test]
  apply continue_eq
  intro _
  rw [Query.bind,KeyedTableComposition.method_eq]
  apply continue_eq;intro _
  rw [Query.bind,Query.run,KeyedMethods.method_eq]
  cases Keyed.run s.reg table.kind i table.entries .size with
  | none => rfl
  | some r => obtain ⟨out,xs⟩ := r;cases out <;> rfl

def read (s : KeyedCombine.State) (i : ObjectId) (k : Key) : KeyedRecordComposition.Hook :=
  if k = Keyed.sizeKey then .read fun h =>
    (isolate () (size {s with heap := h} i)).bind fun result => .done (.normal result.1)
  else KeyedRecordComposition.read i k

theorem read_eq (s : KeyedCombine.State) (i : ObjectId) (k : Key) (h : World) :
    effect (read s i k) h = readNative s h i k := by
  rw [read,readNative]
  split
  · rw [effect,Flow.Linear.sequence,isolate_eq,Query.result,size_eq]
    cases sizeRead {s with heap := h} i <;> rfl
  · exact KeyedRecordComposition.read_eq ..

def acquire (s : KeyedCombine.State) : KeyedGetRecord.Methods ObjectBox.State :=
  {KeyedRecordComposition.acquire with read := read s}

theorem models (s : KeyedCombine.State) : KeyedGetRecord.Models (acquire s) (recordOps s) :=
  ⟨read_eq s, KeyedRecordComposition.acquisition.number⟩

def get (s : KeyedCombine.State) (i j : ObjectId) : Query.Op Native :=
  match s.table i with
  | some ⟨.set,xs⟩ =>
    fetch (s.table j) fun table =>
    (isolate s.heap (KeyedGetRecord.prepare (acquire s) (recordOps s) (KeyedTable.slots s)
      (.object i) (.object j))).bind fun
      | (.normal r,_) => insist (decide (check table r)) (.done ⟨xs,table,r⟩)
      | _ => .blocked "invalid native set argument"
  | _ => .blocked "not a Set"

theorem get_eq (s : KeyedCombine.State) (i j : ObjectId) :
    Query.eval (get s i j) = native s i j := by
  unfold get native
  cases s.table i with
  | none => rfl
  | some table =>
    obtain ⟨kind,entries⟩ := table
    cases kind with
    | set =>
      dsimp only
      rw [Query.lookup]
      apply continue_eq
      intro t
      rw [Query.bind,Query.run,KeyedGetRecord.prepare_eq (models s)]
      apply continue_eq
      rintro ⟨out,h⟩
      cases out with
      | normal r => dsimp only; rw [Query.test];rfl
      | _ => rfl
    | _ => rfl

theorem get_iff :
    Trace (get s i j) () n () ↔ Prepared s i j n := by
  rw [Trace,Query.trace,get_eq,native_iff]

def operands (s : KeyedCombine.State) (c : Call) : Query.Op (ObjectId × ObjectId) :=
  fetch (KeyedTable.bound s c.receiver) fun i =>
    (KeyedTableComposition.expect s.heap i (key c.op.method.label)
      (.object (KeyedRecord.method c.op))).bind fun _ =>
    fetch (KeyedTable.bound s c.other) fun j => .done (i,j)

theorem operands_eq (s : KeyedCombine.State) (c : Call) :
    Query.eval (operands s c) = resolve s c := by
  rw [operands,Query.lookup,resolve]
  apply continue_eq;intro _
  rw [Query.bind,KeyedTableComposition.expect_eq]
  apply continue_eq;intro _
  rw [Query.lookup];rfl

end JsProof.Test262.KeyedCombineComposition
