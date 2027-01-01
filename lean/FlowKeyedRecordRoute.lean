import FlowKeyedRecordValues

/-!
The receiver and the argument are both evaluated before the slot
gate. A TypeError from GetSetRecord keeps the heap left by size
conversion, even if a later required method is absent.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedRecordComposition
open Values Objects Flow.Linear KeyedRecord
open GeneratorMeta (V key flag num)
open ObjectBox (World)
open CompoundAccess (plain)
open KeyedGate (Trace)
variable {s t : KeyedRecord.State} {h u : World} {i : ObjectId} {v : V} {k : Key}
  {op : KeyedRecord.Operation} {c : Call} {e : KeyedRecord.Expr} {sh : KeyedRecord.Shape}
  {xs ys : List Cmd} {p : KeyedRecord.Program} {strict : Bool}


def receiver (op : KeyedRecord.Operation) : Route → Plan V
  | .direct x => .read fun s =>
    fetch (KeyedTable.bound s.data x) fun i =>
    fetch (KeyedTable.verifyRead s.heap i (key op.method.label) (.object (method op))) fun _ =>
      .done (.object i)
  | .prototype e => .read fun s =>
    fetch (locate s op) fun _ =>
    fetch (callRead s op) fun _ => value e
  | .alias e => .read fun s =>
    fetch (aliasRead s op) fun _ =>
    fetch (callRead s op) fun _ => value e

theorem receiver_eq (op : KeyedRecord.Operation) (r : Route) (s : KeyedRecord.State) :
    effect (receiver op r) s = origin s op r := by
  cases r with
  | direct x =>
    rw [receiver,effect,Flow.Linear.lookup,origin]
    apply continue_eq;intro id
    rw [Flow.Linear.lookup];rfl
  | prototype e | alias e =>
    rw [receiver,effect,Flow.Linear.lookup,origin]
    apply continue_eq;intro _
    rw [Flow.Linear.lookup]
    apply continue_eq;intro _
    exact value_eq ..

def getRecord (self other : V) : Plan (Objects.Completion Keyed.Record) :=
  .read fun s =>
    heap.lift id (KeyedGetRecord.prepare acquire ops (KeyedTable.slots s.data) self other)

theorem getRecord_eq (self other : V) (s : KeyedRecord.State) :
    effect (getRecord self other) s =
      (Keyed.prepare ops (KeyedTable.slots s.data) s.heap self other).map fun result =>
        (result.1,s.update result.2) := by
  rw [getRecord,effect,lift_eq,KeyedGetRecord.prepare_eq acquisition];rfl

theorem wrong_self {self other : V} (bad : Keyed.slot (KeyedTable.slots s.data) self ≠ some .set) :
    Trace (getRecord self other) s .typeError s := by
  rw [Trace,trace_iff,getRecord_eq,Keyed.unsupported_receiver bad];rfl

def reject (c : Call) : Plan Unit :=
  (receiver c.op c.route).bind fun self =>
  (value c.other).bind fun other =>
  (getRecord self other).bind fun
    | .typeError => .done ()
    | _ => .blocked "expected Set operation to throw TypeError"

theorem reject_eq (c : Call) (s : KeyedRecord.State) :
    store (reject c) s = rejects s c := by
  rw [reject,rejects]
  apply store_on (receiver_eq ..)
  intro self t
  apply store_on (value_eq ..)
  intro other u
  dsimp only
  rw [store_bind,getRecord_eq]
  cases Keyed.prepare ops (KeyedTable.slots u.data) u.heap self other with
  | none => rfl
  | some pair =>
    obtain ⟨out,h⟩ := pair
    cases out <;> rfl

theorem rejected : Trace (reject c) s () t ↔ Rejected s c t := by
  rw [Trace,store_trace,reject_eq,rejects_iff]

theorem cause (ok : Trace (reject c) s () t) :
    ∃ self u other w, Trace (receiver c.op c.route) s self u ∧ Trace (value c.other) u other w ∧
      ((Keyed.slot (KeyedTable.slots w.data) self ≠ some .set ∧ t = w) ∨
       ∃ i h, self = .object i ∧ KeyedTable.slots w.data i = some .set ∧
         Trace (KeyedGetRecord.record acquire ops other) w.heap .typeError h ∧ t = w.update h) := by
  obtain ⟨self,u,other,w,found,arg,res⟩ := (rejected.mp ok).cause
  refine ⟨self,u,other,w,?_,evaluated.mpr arg,?_⟩
  · rw [Trace,trace_iff,receiver_eq,origin_iff];exact found
  · rcases res with slot | ⟨id,h,eq,slot,bad,same⟩
    · exact .inl slot
    · refine .inr ⟨id,h,eq,slot,?_,same⟩
      rw [Trace,trace_iff,KeyedGetRecord.record_eq acquisition];exact bad

end JsProof.Test262.KeyedRecordComposition
