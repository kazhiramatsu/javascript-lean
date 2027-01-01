import FlowKeyedMethods

/-!
Normal constructor consumption for an immutable list. Map entries
read the key before the value. The built-in adder must return the
receiver before the next item can run. Blockage is not an abrupt
completion or evidence about iterator cleanup.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedMethods
open Values Objects Flow.Linear
open Keyed (Table Entry Registered Request Read)
open KeyedGate (Trace)
variable {kind : Keyed.Kind} {reg : Registered} {id : ObjectId} {xs ys : Table}
  {req : Request} {out : Objects.Completion Objects.Value} {read : Read}
  {v : Objects.Value} {items more : List Objects.Value}


def pair (read : Read) (kind : Keyed.Kind) (item : Objects.Value) : Code Table Entry :=
  if kind.paired then
    match item with
    | .object i =>
      fetch (read i (Assign.indexKey 0)) fun key =>
      fetch (read i (Assign.indexKey 1)) fun val => .done ⟨key,val⟩
    | _ => .blocked "map entry is not an object"
  else .done ⟨item,.undef⟩

theorem pair_eq (read : Read) (kind : Keyed.Kind) (v : Objects.Value) (xs : Table) :
    effect (pair read kind v) xs = (Keyed.entry read kind v).map fun e => (e,xs) := by
  unfold pair Keyed.entry
  cases kind.paired with
  | false => rfl
  | true =>
    cases v with
    | object i =>
      dsimp only [ite_true]
      cases read i (Assign.indexKey 0) with
      | none => rfl
      | some _ => cases read i (Assign.indexKey 1) <;> rfl
    | _ => rfl

def recognize (id : ObjectId) : Objects.Completion Objects.Value → Code Table Unit
  | .normal (.object returned) =>
    Flow.Linear.require (returned = id) (.done ())
  | _ => .blocked "adder did not return a collection"

def push (read : Read) (reg : Registered) (kind : Keyed.Kind) (id : ObjectId) (v : Objects.Value) :=
  (pair read kind v).bind fun item =>
    (method reg kind id (.store item.key item.value)).bind (recognize id)

theorem recognized :
    Trace (recognize id out) xs () ys ↔ out = .normal (.object id) ∧ xs = ys := by
  cases out with
  | normal v =>
    cases v with
    | object j =>
      rw [recognize,KeyedSchedule.checked,KeyedSchedule.finish,and_iff_right rfl,
        Objects.Completion.normal.injEq,Objects.Value.object.injEq]
    | primitive | symbol =>
      exact ⟨(fun bad => nomatch bad),fun bad => nomatch bad.1⟩
  | _ =>
    exact ⟨(fun bad => nomatch bad),fun bad => nomatch bad.1⟩

theorem pushed :
    Trace (push read reg kind id v) xs () ys ↔
      ∃ e, Keyed.EntryOf read kind v e ∧ Keyed.Executes reg kind id xs
        (.store e.key e.value) ⟨.normal (.object id),ys⟩ := by
  rw [push,KeyedSchedule.joined]
  constructor
  · rintro ⟨e,t,first,next⟩
    rw [Trace,trace_iff,pair_eq] at first
    obtain ⟨resp,z,called,checked⟩ := KeyedSchedule.joined.mp next
    obtain ⟨rfl,rfl⟩ := recognized.mp checked
    cases h : Keyed.entry read kind v with
    | none => rw [h] at first;cases first
    | some _ => rw [h] at first;cases first;exact ⟨_,Keyed.entry_iff.mp h,method_iff.mp called⟩
  · rintro ⟨e,entry,run⟩
    refine ⟨e,xs,?_,KeyedSchedule.joined.mpr
      ⟨_,ys,method_iff.mpr run,recognized.mpr ⟨rfl,rfl⟩⟩⟩
    rw [Trace,trace_iff,pair_eq,Keyed.entry_iff.mpr entry];rfl

def consume (read : Read) (reg : Registered) (kind : Keyed.Kind) (id : ObjectId) :=
  KeyedSchedule.schedule (push read reg kind id)

theorem consumed :
    Trace (consume read reg kind id items) xs () ys ↔ Keyed.Consumes read reg kind id xs items ys := by
  induction items generalizing xs with
  | nil =>
    constructor
    · intro ok;cases (KeyedSchedule.finish.mp ok).2;exact .empty
    · intro ok;cases ok;exact KeyedSchedule.finish.mpr ⟨rfl,rfl⟩
  | cons i tail ih =>
    change Trace ((push read reg kind id i).bind fun _ => consume read reg kind id tail) xs () ys ↔ _
    rw [KeyedSchedule.joined]
    constructor
    · rintro ⟨⟨⟩,_,first,rest⟩
      obtain ⟨_,entry,put⟩ := pushed.mp first
      exact .step entry put (ih.mp rest)
    · intro ok
      cases ok with
      | step entry put rest => exact ⟨(),_,pushed.mpr ⟨_,entry,put⟩,ih.mpr rest⟩

theorem append :
    Trace (consume read reg kind id (items ++ more)) xs () ys ↔
      ∃ zs, Trace (consume read reg kind id items) xs () zs ∧
        Trace (consume read reg kind id more) zs () ys := KeyedSchedule.append

theorem consume_eq (read : Read) (reg : Registered) (kind : Keyed.Kind) (id : ObjectId)
    (items : List Objects.Value) (xs : Table) :
    store (consume read reg kind id items) xs = Keyed.consume read reg kind id xs items := by
  cases h : Keyed.consume read reg kind id xs items with
  | some ys => exact store_trace.mp (consumed.mpr (Keyed.consume_iff.mp h))
  | none =>
    cases ran : store (consume read reg kind id items) xs with
    | none => rfl
    | some ys => cases h.symm.trans (Keyed.consume_iff.mpr (consumed.mp (store_trace.mpr ran)))

end JsProof.Test262.KeyedMethods
