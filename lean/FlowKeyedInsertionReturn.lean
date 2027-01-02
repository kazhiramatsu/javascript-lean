import FlowKeyedInsertionGate

/-!
A computed callback can replace the table or mutate it before an
exception. Only the normal continuation performs a second table read.
Both abrupt continuations return the callback's complete state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedInsertion
open Objects Flow.Linear
open Objects.Keyed (Table)
open Objects.Keyed.Insert (Methods Owner Request Response Phase Decision)
open KeyedGate (Trace)
variable {S : Type} {s t : S} {ops : Methods S}
  {q : Request} {i : ObjectId} {o : Owner} {xs : Table} {k v : Objects.Value}
  {r : Response S}


abbrev Call (S : Type) :=
  Objects.Value → Objects.Value → List Objects.Value → Code S (Objects.Completion Objects.Value)

def Models (call : Call S) (ops : Methods S) :=
  ∀ fn self args s, effect (call fn self args) s = ops.call s fn self args

variable {call : Call S} {completion : Objects.Completion Objects.Value}

def resume (ops : Methods S) (o : Owner) (i : ObjectId) (k : Objects.Value) :
    Objects.Completion Objects.Value → Code S Result
  | .normal v => .read fun s =>
    fetch (ops.table s i) fun (b,xs) =>
    insist (decide (b = o.kind)) <|
    commit ops o i xs k v (if (Keyed.lookup k xs).isSome then .replace else .append)
  | .throwValue v => .done (.abrupt,.throwValue v)
  | .typeError => .done (.abrupt,.typeError)

theorem resume_eq (ops : Methods S) (o : Owner) (i : ObjectId) (k : Objects.Value)
    (result : Objects.Completion Objects.Value) (s : S) :
    effect (resume ops o i k result) s =
      (Keyed.Insert.after ops s o i k result).map splitResult := by
  cases result with
  | normal v =>
    rw [resume,effect,Flow.Linear.lookup,Keyed.Insert.after]
    cases ops.table s i with
    | none => rfl
    | some pair =>
      rcases pair with ⟨b,xs⟩
      dsimp only [Bind.bind,Option.bind]
      rw [Flow.Linear.test]
      cases (guard (decide (b = o.kind)) : Option Unit) <;> rfl
  | _ => rfl

theorem resume_iff :
    Trace (resume ops o i k completion) s (r.phase,r.result) r.store ↔
    Keyed.Insert.Finishes ops s o i k completion r := by
  rw [Trace,trace_iff,resume_eq,← Keyed.Insert.after_iff]
  exact split_iff

def missing (ops : Methods S) (call : Call S) (q : Request) (i : ObjectId)
    (xs : Table) (k : Objects.Value) : Code S Result :=
  match q.op with
  | .direct => commit ops q.owner i xs k q.argument .direct
  | .computed => (call q.argument .undef [k]).bind (resume ops q.owner i k)

theorem missing_eq (valid : Models call ops) (q : Request) (i : ObjectId)
    (xs : Table) (k : Objects.Value) (s : S) :
    effect (missing ops call q i xs k) s =
      (Keyed.Insert.miss ops s q i xs k).map splitResult := by
  unfold missing Keyed.Insert.miss
  cases q.op with
  | direct => rfl
  | computed =>
    dsimp only
    rw [Flow.Linear.sequence,valid]
    cases ops.call s q.argument .undef [k] with
    | none => rfl
    | some pair => exact resume_eq ops q.owner i k pair.1 pair.2

theorem missing_iff (valid : Models call ops) :
    Trace (missing ops call q i xs k) s (r.phase,r.result) r.store ↔
    Keyed.Insert.Missing ops s q i xs k r := by
  rw [Trace,trace_iff,missing_eq valid,← Keyed.Insert.miss_iff]
  exact split_iff

theorem throw_kept (op : q.op = .computed)
    (ran : Trace (call q.argument .undef [k]) s (.throwValue v) t) :
    Trace (missing ops call q i xs k) s (.abrupt,.throwValue v) t := by
  rw [missing,op]
  exact KeyedSchedule.joined.mpr ⟨_,_,ran,KeyedSchedule.finish.mpr ⟨rfl,rfl⟩⟩

theorem reload (op : q.op = .computed)
    (ran : Trace (call q.argument .undef [k]) s (.normal v) t) :
    Trace (missing ops call q i xs k) s (r.phase,r.result) r.store ↔
    Keyed.Insert.Finishes ops t q.owner i k (.normal v) r := by
  rw [missing,op,← resume_iff]
  dsimp only
  rw [Trace,Trace,trace_iff,trace_iff,Flow.Linear.sequence,trace_iff.mp ran]
  rfl

end JsProof.Test262.KeyedInsertion
