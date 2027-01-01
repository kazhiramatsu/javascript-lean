import FlowClassComputedExpression
import FlowClassCall
import FlowComponent
import Test262ComputedInstall

/-!
The name environment and ordinary object heap share the state of one
machine. A component cannot mutate the other component's projection.
Method expansion is always the same as for non-computed classes.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ComputedFlow
open Values Objects WithComputed
open Flow (Plan Runs)
open ClassFlow (Dispatch Reply ProgramStep)

abbrev ScriptStep := Plan State Dispatch Reply

def heap : Flow.Component Store Dispatch Reply State Dispatch Reply where
  view := State.heap
  put := fun s h => {s with heap := h}
  read_put := fun _ _ => rfl
  put_read := fun _ => rfl
  last := fun _ _ _ => rfl
  send := id
  pack := id
  unpack := some
  roundtrip := fun _ => rfl

def scope : Flow.Component Global Empty Unit State Dispatch Reply where
  view := State.global
  put := fun s g => {s with global := g}
  read_put := fun _ _ => rfl
  put_read := fun _ => rfl
  last := fun _ _ _ => rfl
  send := Empty.elim
  pack := fun _ => .normal .undef
  unpack := fun _ => some ()
  roundtrip := fun _ => rfl

def expand : Flow.Expansion State Dispatch Reply :=
  fun q => heap.lift id (ClassFlow.expand q)

abbrev machine := Flow.plain expand

theorem heap_fits : heap.Fits ClassFlow.machine machine :=
  ⟨fun _ => rfl,fun _ _ => Iff.rfl⟩

theorem scope_fits : scope.Fits names machine :=
  ⟨fun q => (nomatch q),fun q => nomatch q⟩

variable {α β : Type} {s t : State} {a : α} {b : β}

def onHeap (p : ProgramStep α) : ScriptStep α := heap.lift id p

theorem on_heap {p : ProgramStep α} :
    Runs machine (onHeap p) s a t ↔
      Runs ClassFlow.machine p s.heap a t.heap ∧ s.global = t.global := by
  rw [onHeap,heap_fits.runs_iff]
  exact ⟨fun ⟨x,y⟩ => ⟨x,by have same := congrArg State.global y; exact same⟩,fun ⟨x,y⟩ =>
    ⟨x,congrArg (fun g => State.mk g t.heap) y⟩⟩

def evaluate (e : Expression) : ScriptStep Prim := scope.lift id (expression e)

theorem evaluate_iff {e : Expression} {v : Prim} :
    Runs machine (evaluate e) s v t ↔
      e.eval s.global = some (v,t.global) ∧ s.heap = t.heap := by
  rw [evaluate,scope_fits.runs_iff,expression_iff]
  exact ⟨fun ⟨x,y⟩ => ⟨x,by have same := congrArg State.heap y; exact same⟩,fun ⟨x,y⟩ =>
    ⟨x,congrArg (fun h => State.mk t.global h) y⟩⟩

def requireSome (o : Option α) (k : α → ScriptStep β) : ScriptStep β :=
  match o with
  | none => .blocked "missing computed result"
  | some x => k x

theorem required {o : Option α} {k : α → ScriptStep β} :
    Runs machine (requireSome o k) s b t ↔ ∃ x, o = some x ∧ Runs machine (k x) s b t := by
  cases o with
  | none => exact ⟨fun q => (by cases q),fun ⟨_,bad,_⟩ => by cases bad⟩
  | some a => exact ⟨fun q => ⟨a,rfl,q⟩,fun ⟨_,e,q⟩ => by cases e; exact q⟩

theorem computed_key {e : Expression} {convert : Prim → Option Key}
    {k : Key → ScriptStep β} :
    Runs machine ((evaluate e).bind fun v => requireSome (convert v) k) s b t ↔
      ∃ v g key, e.eval s.global = some (v,g) ∧ convert v = some key ∧
        Runs machine (k key) ⟨g,s.heap⟩ b t := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨v,⟨g,h⟩,eval,rest⟩
    obtain ⟨ok,eq⟩ := evaluate_iff.mp eval
    change s.heap = h at eq
    subst h
    obtain ⟨key,converted,ran⟩ := required.mp rest
    exact ⟨v,g,key,ok,converted,ran⟩
  · rintro ⟨v,g,key,eval,converted,ran⟩
    exact ⟨v,⟨g,s.heap⟩,evaluate_iff.mpr ⟨eval,rfl⟩,required.mpr ⟨key,converted,ran⟩⟩

end JsProof.Test262.Classes.ComputedFlow
