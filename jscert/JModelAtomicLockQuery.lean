import JModelAsyncWaitInput
import Test262AtomicLockFree

/-!
Consume one position for each actual isLockFree query. Loading a
stored symbolic answer or checking its type leaves the position fixed.
The profile explicitly selects how eight-byte answers are shared.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AtomicLockQuery
open Test262 Test262.AtomicLockFree
open Flow.Linear (Code machine fetch effect)
open GeneratorMeta (ascii)
variable {stable : Bool} {s t : AtomicLockFree.State} {x : AtomicLockFree.Input}
    {a : Answer} {u : Symbolic} {e : AtomicLockFree.Expr}

def ask (stable : Bool) (x : AtomicLockFree.Input) : Code AtomicLockFree.State Answer :=
  .read fun s => fetch x.value fun n =>
    .write {s with position := s.position + 1} (.done (answer stable s.position n))

theorem ask_eq (stable : Bool) (x : AtomicLockFree.Input) (s : AtomicLockFree.State) :
    effect (ask stable x) s = query stable s x := by
  rw [ask,effect,Flow.Linear.lookup,query]
  cases x.value <;> rfl

theorem ask_iff : Flow.Runs machine (ask stable x) s a t ↔ query stable s x = some (a,t) := by
  rw [Flow.Linear.runs_iff,ask_eq]

theorem advanced (h : Flow.Runs machine (ask stable x) s a t) :
    ∃ n, x.value = some n ∧ a = AtomicLockFree.lookup stable s.position (Objects.ArraySearch.truncate n) ∧
      t = {s with position := s.position+1} :=
  queried (ask_iff.mp h)

def read (stable : Bool) : AtomicLockFree.Expr → Code AtomicLockFree.State Symbolic
  | .query x => (ask stable x).bind fun a => .done (.answer a)
  | .saved slot => .read fun s => fetch (s.slots slot) fun v => .done (.answer v)
  | .typeOf slot => .read fun s =>
      fetch (s.slots slot) fun _ => .done (.text (ascii "boolean"))
  | .text text => .done (.text text)
  | .flag flag => .done (.answer (.fixed flag))

theorem read_iff :
    Flow.Runs machine (read stable e) s u t ↔ evaluate stable s e = some (u,t) := by
  rw [Flow.Linear.runs_iff]
  cases e with
  | query x =>
    rw [read,Flow.Linear.sequence,ask_eq,evaluate]
    cases query stable s x <;> rfl
  | saved slot | typeOf slot =>
    rw [read,effect,Flow.Linear.lookup,evaluate]
    cases s.slots slot <;> rfl
  | text | flag => rfl

end JsProof.JSCert.Registered.AtomicLockQuery
