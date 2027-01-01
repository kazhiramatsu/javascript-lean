import FlowLinearBuilder
import FlowPromiseNative
import Test262AsyncPromiseCapabilityFlow

/-!
Compile the dependent capability language. Its old Move retains a
native segment and the prefix of the action ledger. The projection
used to construct fragments forgets the proofs and keeps the full
state, preserving both kinds of evidence on every successful trace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseCapabilityComposition
open AsyncPromiseCapability hiding Flow
open PromiseMethod (Pair World Job)
open Flow.Linear (Code effect store fetch insist expansion)
open Flow.Linear.Builder (Fragment)
open Async (Outcome)


abbrev Source := AsyncPromiseCapability.Flow

theorem erased {A B : Type} (x : Source A) (k : A → Source B) (s : State) :
    (x >>= k).erase s = (x.erase s >>= fun r => (k r.1).erase r.2) := by
  change (AsyncPromiseCapability.Flow.bind x k).erase s = _
  unfold AsyncPromiseCapability.Flow.erase AsyncPromiseCapability.Flow.bind
  dsimp only
  cases x.run s with
  | none => rfl
  | some r =>
    dsimp only [Option.bind_eq_bind,Option.bind,Option.pure_def]
    cases (k r.result).run r.final <;> rfl

def model : Flow.Linear.Builder.Model Source State where
  run x := x.erase
  done _ _ := rfl
  next := erased

abbrev Compiled {A : Type} (x : Source A) := Fragment model x

variable {A B : Type} {x : Source A} {k : A → Source B}

def ret (a : A) : Compiled (pure a) := Flow.Linear.Builder.value a

def bind (first : Compiled x) (more : ∀ a, Compiled (k a)) : Compiled (x >>= k) :=
  Flow.Linear.Builder.seq first more

def halt : Compiled (unavailable (α := A)) := ⟨.blocked "missing capability",fun _ => rfl⟩

def inspect : Compiled snapshot := ⟨.read fun s => .done s,fun _ => rfl⟩

def note (a : Action) : Compiled (record a) :=
  ⟨.read fun s => .write {s with actions := s.actions ++ [a]} (.done ()),fun _ => rfl⟩

def overrideOn (v : Bool) : Compiled (setOverride v) :=
  ⟨.read fun s => .write {s with override := v,actions := s.actions ++ [.override v]} (.done ()),
    fun _ => rfl⟩

def derivedOn (b : Bool) : Compiled (setDerived b) :=
  ⟨.read fun s => .write {s with bad := b,actions := s.actions ++ [.derived b]} (.done ()),
    fun _ => rfl⟩

theorem retained {a : A} {s t : State} (p : Compiled x)
    (h : Flow.VM.Trace expansion (Flow.VM.start p.code s) (Flow.VM.start (.done a) t)) :
    PromiseMethod.Segment s.world t.world ∧ ∃ added, t.actions = s.actions ++ added :=
  AsyncPromiseCapability.Flow.preserved (p := x) (p.trace.mp h)

def world : Flow.Linear.Projection World State :=
  Flow.Linear.projection State.world (fun s w => {s with world := w})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def grant : Compiled allocate where
  code := world.lift id PromiseNative.grant
  runs s := by rw [Flow.Linear.lift_eq,PromiseNative.grant_eq]; rfl

def localStep (op : World → Option World)
    (proof : ∀ {s t}, op s = some t → PromiseMethod.Segment s t)
    (p : PromiseMethodComposition.Small Unit) (law : ∀ w, store p w = op w) :
    Compiled (nativeStep op proof) where
  code := world.lift id p
  runs s := by
    rw [Flow.Linear.lift_eq,Flow.Linear.store_effect,law]
    change ((op s.world).map _).map _ = (nativeStep op proof).erase s
    unfold AsyncPromiseCapability.Flow.erase nativeStep
    dsimp only
    split <;> rename_i eq <;> rw (occs := .pos [1]) [eq] <;> rfl

end JsProof.Test262.AsyncPromiseCapabilityComposition
