import JModelIteratorActionsEager
import Test262IteratorInputsDispatch

/-!
Dispatch for any fixed limit and action context. Deferred calls save the captured record and instruction, while eager calls run a bounded cursor and materialize its result in the final heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorApply
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data localValue)
open IteratorPlan (Method staticRead)
open GeneratorMeta (V key)
open Iteration.Guard (Context Limit)
open Iteration.Helper (Request)
open IteratorTrace (Response required expose)
variable {ops : Hooks Cell} {cx : Context Cell} {m : Method} {k : Option Limit}
  {r : Record} {self arg : V} {seed : Option V} {fuel : Nat} {h t : Memory}
  {result : Objects.Completion V} {i : ObjectId}

def eager (ops : Hooks Cell) (r : Record) (op : Iteration.Eager.Op) (fuel : Nat) :=
  (EagerPlan.drive ops r fuel ⟨op,0⟩).bind fun exit => emit fun t => expose (exit,t)

theorem eager_eq (ops : Hooks Cell) (r : Record) (op : Iteration.Eager.Op)
    (fuel : Nat) (h : Memory) :
    effect (eager ops r op fuel) h = IteratorInputs.eager ops h r op fuel := by
  rw [eager,sequence,EagerPlan.drive_eq,IteratorInputs.eager]
  cases Iteration.Eager.drive ops r h ⟨op,0⟩ fuel with
  | none => rfl
  | some z => obtain ⟨exit,t⟩ := z; rfl

def allocate (r : Record) (op : Iteration.Helper.Op) : Code Memory (Objects.Completion V) :=
  (IteratorBoxing.helper r op).bind fun i => .done (.normal (.object i))

def defer (r : Record) : Method → V → Option Limit → Code Memory (Objects.Completion V)
  | .drop,_,some n => allocate r (.drop n)
  | .take,_,some n => allocate r (.take n)
  | .map,.object fn,none => allocate r (.map fn)
  | .filter,.object fn,none => allocate r (.filter fn)
  | .flatMap,.object fn,none => allocate r (.flatMap fn)
  | _,_,_ => .blocked "expected a valid lazy instruction"

theorem defer_eq (suspends : m.suspends = true) (arg : V) (k : Option Limit)
    (r : Record) (seed : Option V) (h : Memory) :
    effect (defer r m arg k) h = IteratorTrace.start h r seed m arg k := by
  cases m <;> try cases suspends
  all_goals cases arg <;> cases k <;> rfl

def resume (ops : Hooks Cell) (m : Method) (arg : V) (seed : Option V) (fuel : Nat) :
    IteratorGate.Checked → Code Memory (Objects.Completion V)
  | .normal (k,r) =>
    if m.suspends then defer r m arg k
    else fetch (IteratorInputs.operation seed m arg) fun op => eager ops r op fuel
  | .typeError => .done .typeError
  | .throwValue e => .done (.throwValue e)

theorem resume_eq (ops : Hooks Cell) (m : Method) (arg : V) (seed : Option V)
    (fuel : Nat) (ready : IteratorGate.Checked) (h : Memory) :
    effect (resume ops m arg seed fuel ready) h =
      IteratorInputs.resume ops m arg seed fuel (ready,h) := by
  cases ready with
  | normal value =>
    obtain ⟨k,r⟩ := value
    rw [resume,IteratorInputs.resume]
    split
    · exact defer_eq (by assumption) _ _ _ _ _
    · rw [Flow.Linear.lookup]
      apply continue_eq
      intro op
      exact eager_eq _ _ _ _ _
  | _ => rfl

end JsProof.JSCert.Registered.IteratorApply
