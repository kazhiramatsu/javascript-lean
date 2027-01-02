import JModelIteratorConcatCommands

/-!
Command evaluation allocates literals, exposes the hook table in State, evaluates requests and reads result fields from their post-state. Every command reports its full resulting state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ConcatClient
open Test262 Objects
open GeneratorMeta (V)
open IteratorPlan (Binding staticRead)
open IteratorTrace (Memory Response data root setLocal localValue helperProto reserve)
open IteratorBox.Driver (Actions core byRequest property)
open IteratorConcat (Session Query Command Destiny Target)
open Iteration.Helper (Request phase)
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch
  isolate isolate_eq update update_eq)

def different (x y : String) : Code IteratorConcat.State Unit :=
  .read fun s => fetch (localValue s.heap x) fun
    | .object i => fetch (localValue s.heap y) fun
      | .object j => insist (decide (i ≠ j)) (.done ())
      | _ => .blocked "expected second result object"
    | _ => .blocked "expected first result object"

theorem different_eq (x y : String) (s : IteratorConcat.State) :
    store (different x y) s = IteratorConcat.different s x y := by
  rw [different,store_read,store_fetch,IteratorConcat.different]
  apply continue_eq
  intro v
  cases v with
  | object i =>
    dsimp only
    rw [store_fetch]
    apply continue_eq
    intro w
    cases w with
    | object j =>
      dsimp only
      rw [store_test]
      rfl
    | _ => rfl
  | _ => rfl

def command : Command → Code IteratorConcat.State Unit
  | .classes => .read fun s => fetch (IteratorConcat.classes s.heap) fun h =>
    .write {s with heap := h} (.done ())
  | .counter b x n => assign b x (.primitive (.number n))
  | .object b x v => .read fun s =>
    let (i,h) := s.heap.allocate (IteratorFrom.result v)
    .write {s with heap := h} (assign b x (.object i))
  | .methods b x v => .read fun s =>
    let (i,t) := IteratorConcat.make s v
    .write t (assign b x (.object i))
  | .iterable b x => .read fun s =>
    let (i,t) := IteratorConcat.wrap s (.iterable x)
    .write t (assign b "iterable" (.object i))
  | .uninitialized => assign .mutable "iterator" .undef
  | .assign b x target => create b x target
  | .request q dst err => request q dst err
  | .same x k d => .read fun s =>
    insist (decide (IteratorTrace.read s.heap x k = some (.primitive d))) (.done ())
  | .different x y => different x y

theorem command_eq (c : Command) (s : IteratorConcat.State) :
    store (command c) s = IteratorConcat.run s c := by
  cases c with
  | classes => rw [command,store_read,store_fetch,IteratorConcat.run]; rfl
  | counter | uninitialized => exact assign_eq s _ _ _
  | object | methods | iterable => rw [command,store_read,store_write,assign_eq]; rfl
  | assign => exact create_eq s _ _ _
  | request => exact request_eq s _ _ _
  | same => rw [command,store_read,store_test,IteratorConcat.run]; rfl
  | different => exact different_eq _ _ s

def event (c : Command) : Code IteratorConcat.State IteratorConcat.State :=
  (command c).bind fun _ => .read fun z => .done z

theorem event_iff {c : Command} {s z t : IteratorConcat.State} :
    Ends (event c) s z t ↔ IteratorConcat.Step s z c ∧ z = t := by
  rw [event,AsyncMachine.bind,← IteratorConcat.step_iff,← command_eq]
  constructor
  · rintro ⟨⟨⟩,_,one,last⟩
    have h := Flow.Linear.trace_iff.mp last
    cases h
    exact ⟨store_iff.mp (relation.mp one),rfl⟩
  · rintro ⟨ran,rfl⟩
    exact ⟨(),z,relation.mpr (store_iff.mpr ran),relation.mpr (.read .done)⟩

end JsProof.JSCert.Registered.ConcatClient
