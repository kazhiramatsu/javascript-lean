import FlowEvalReference
import FlowEvalTransfer
import Test262EvalScopesQuery

/-!
The observable heap contains both the ordinary objects and frame
cells. The environment chain and receiver are separate. Eval restores
these control fields while keeping the updated heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalScopesComposition
open Flow.Linear
open Values (Text)
open GeneratorMeta (V key num str flag)
open Objects.Compound
open EvalScopes (State context evaluator)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store)
variable {s t u : State} {caller direct strict : Bool} {text : Text}
  {v : V} {name : String}


def heap : Projection EvalScopes.Store State :=
  projection State.heap (fun s h => {s with heap := h})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def load (strict : Bool) (name : String) : Code State V :=
  .read fun s => heap.lift Prod.snd (EvalReference.read (context name strict) s.chain)

theorem load_eq (strict : Bool) (name : String) (s : State) :
    effect (load strict name) s = EvalScopes.load s strict name := by
  rw [load,effect,lift_eq]
  dsimp only [heap,projection]
  cases first : effect (EvalReference.read (context name strict) s.chain) s.heap with
  | none =>
    cases hit : EvalScopes.load s strict name with
    | none => rfl
    | some pair =>
      obtain ⟨v,t⟩ := pair
      obtain ⟨r,h,found,rfl⟩ := EvalScopes.load_iff.mp hit
      have same := trace_iff.mp (EvalReference.read_iff.mpr found)
      rw [first] at same
      cases same
  | some pair =>
    obtain ⟨⟨r,v⟩,h⟩ := pair
    exact (EvalScopes.load_iff.mpr
      ⟨_,_,EvalReference.read_iff.mp (trace_iff.mpr first),rfl⟩).symm

theorem load_iff :
    Trace (load strict name) s v t ↔ EvalScopes.Loaded s strict name v t := by
  rw [Trace,trace_iff,load_eq,EvalScopes.load_iff]

def update (name : String) (v : V) : Code State Unit :=
  heap.lift id (EvalReference.write (context name false) EvalScopes.global v)

theorem update_eq (name : String) (v : V) (s : State) :
    store (update name v) s = s.update name v := by
  rw [update,lift_store]
  dsimp only [heap,projection]
  rw [State.update]
  cases hit : Env.write (context name false) s.heap EvalScopes.global v with
  | some pair =>
    obtain ⟨r,h⟩ := pair
    cases r with
    | normal x =>
      cases x
      rw [store_trace.mp (EvalReference.write_iff.mpr hit)]
      rfl
    | _ =>
      cases found : store (EvalReference.write (context name false) EvalScopes.global v) s.heap with
      | none => rfl
      | some t =>
        have same := EvalReference.write_iff.mp (store_trace.mpr found)
        rw [hit] at same
        cases same
  | none =>
    cases found : store (EvalReference.write (context name false) EvalScopes.global v) s.heap with
    | none => rfl
    | some t =>
      have same := EvalReference.write_iff.mp (store_trace.mpr found)
      rw [hit] at same
      cases same

def enter (i : Nat) (direct : Bool) : Code State Unit :=
  (modify fun s : State => {s with chain := .frame i :: (if direct then s.chain else s.outer)}).bind
    fun _ => if direct then .done () else modify fun s => {s with receiver := EvalScopes.globalThis}

theorem enter_eq (i : Nat) (direct : Bool) (s : State) :
    store (enter i direct) s = some (s.enter i direct) := by
  cases direct <;> rfl

def restore (saved : State) : Code State Unit :=
  modify fun s => {saved with heap := s.heap}

theorem restore_eq (saved s : State) :
    store (restore saved) s = some {saved with heap := s.heap} := rfl

def bindCell (i : Nat) (name : String) (v : V) : Code State Unit :=
  heap.lift id (modify fun h => EvalScopes.setCell h i name v)

theorem bind_eq (i : Nat) (name : String) (v : V) (s : State) :
    store (bindCell i name v) s = some (s.bind i name v) := rfl

end JsProof.Test262.EvalScopesComposition
