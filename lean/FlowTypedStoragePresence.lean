import FlowTypedStorageRead

/-! A canonical numeric index never continues to the prototype. The
ordinary route uses the bounded prototype search and preserves an
exhausted search as a blocked computation, distinct from false. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Test262.TypedStorage
open Objects (Heap Key Found)
open TypedArrayIndex (Snapshot route)
open TypedArrayIndexComposition (descriptor descriptor_eq)
open Flow.Linear (Code machine effect effect_of_implements)
variable {S : Type} {h : Heap S} {a : Snapshot} {key : Key} {fuel : Nat}

def search (a : Snapshot) (key : Key) (fuel : Nat) : Code (Heap S) (Option Found) :=
  Flow.Linear.fetch (route key) fun
    | .ordinary => Flow.OrdinaryAccess.lookup a.record.id key fuel
    | .numeric n => Flow.Linear.ask (descriptor a n) fun d =>
        .done (d.map (Found.mk a.record.id))

theorem search_eq (a : Snapshot) (key : Key) (fuel : Nat) (h : Heap S) :
    effect (search a key fuel) h =
      (TypedArrayIndex.select a h key fuel).map fun d => (d,h) := by
  rw [search,TypedArrayIndex.select]
  cases route key with
  | none => rfl
  | some r =>
    cases r with
    | ordinary =>
      exact effect_of_implements (Flow.OrdinaryAccess.lookup_iff a.record.id key fuel) h
    | numeric n =>
      dsimp only [Flow.Linear.fetch]
      rw [Flow.Linear.ask_eq,descriptor_eq]
      rfl

def has (a : Snapshot) (key : Key) (fuel : Nat) : Code (Heap S) Bool :=
  (search a key fuel).bind fun d => .done d.isSome

theorem has_eq (a : Snapshot) (key : Key) (fuel : Nat) (h : Heap S) :
    effect (has a key fuel) h = (TypedArrayIndex.has a h key fuel).map fun v => (v,h) := by
  rw [has,Flow.Linear.sequence,search_eq,TypedArrayIndex.has]
  cases TypedArrayIndex.select a h key fuel <;> rfl

theorem has_iff {v : Bool} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (has a key fuel) h)
      (Flow.VM.start (.done v) h) ↔ TypedArrayIndex.has a h key fuel = some v := by
  rw [Flow.Linear.trace_iff,has_eq]
  cases TypedArrayIndex.has a h key fuel with
  | none => exact ⟨fun no => (nomatch no),fun no => (nomatch no)⟩
  | some => rw [Option.map_some,Option.some.injEq,Prod.mk.injEq,and_iff_left rfl,Option.some.injEq]

end JsProof.Test262.TypedStorage
