import FlowTypedCallbackChangeBody
import FlowLinearChange

/-! Reconstruct the projected source image at a particular Get. Prior
reads, writes, length observations and detachment are replayed before
the requested descriptor is inspected. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedCallbackChangeComposition
open TypedCallbackChange
open TypedArrayWrite (Layout fromView fromHeap)
open TypedArrayUpdate (Image image)
open Objects.Assign (indexKey)
open GeneratorMeta (V)
open Flow.Linear (Code machine effect store sequence continue_eq expansion)
open Flow.VM (start)

def edit (x : TypedCallbackChange.Step) : Code Image Unit :=
  Flow.Linear.update fun a => move a x

theorem edit_eq (xs : List TypedCallbackChange.Step) (a : Image) :
    store (Flow.Series.compile edit xs) a = replay a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [Flow.Series.compile,Flow.Linear.store_then,edit,Flow.Linear.update_eq,replay]
    apply continue_eq; intro b; exact ih b

def lookup (h : Memory) (i : Nat) : Code Image V :=
  (Flow.Series.compile edit h.extra.steps).bind fun _ =>
    Flow.Linear.fetch (TypedArrayUpdate.numeric (indexKey i)) fun n =>
      .read fun a => Flow.Linear.fetch (TypedArrayIndex.observed .read (a.own n)) .done

theorem lookup_eq (h : Memory) (i : Nat) (a : Image) :
    effect (lookup h i) a = (replay a h.extra.steps >>= fun b =>
      (fetch b i).map (fun v => (v,b))) := by
  rw [lookup,Flow.Linear.resume,edit_eq]
  apply continue_eq; intro b
  rw [Flow.Linear.lookup,fetch]
  cases TypedArrayUpdate.numeric (indexKey i) with
  | none => rfl
  | some n =>
    dsimp only [Option.bind,Bind.bind]
    rw [effect,Flow.Linear.lookup]
    cases TypedArrayIndex.observed .read (b.own n) <;> rfl

theorem lookup_iff {q : Task} {h : Memory} {i : Nat} {v : V} :
    (∃ b, Flow.VM.Trace expansion (Flow.VM.start (lookup h i) (image q.sample))
      (Flow.VM.start (.done v) b)) ↔ q.get h i = some v := by
  rw [TypedCallbackChange.Task.get]
  constructor
  · rintro ⟨b,ran⟩
    rw [Flow.Linear.trace_iff,lookup_eq] at ran
    obtain ⟨a,edits,rest⟩ := Objects.Assign.bind_some_iff.mp ran
    obtain ⟨x,hit,eq⟩ := Objects.Assign.map_some rest
    cases eq
    rw [edits]; exact hit
  · intro hit
    obtain ⟨a,edits,found⟩ := Objects.Assign.bind_some_iff.mp hit
    refine ⟨a,?_⟩
    rw [Flow.Linear.trace_iff,lookup_eq,edits]
    dsimp only [Option.bind,Bind.bind]
    rw [found]; rfl

end JsProof.Test262.TypedCallbackChangeComposition
