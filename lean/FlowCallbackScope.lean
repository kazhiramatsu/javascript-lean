import FlowCallbackBoundary

/-! Compose dynamically selected callback closures with local operations.
The scanner's log is threaded through the whole program even when the
source judgment only observes the heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.Callback.Entry

open Profile (Call Store)
open Objects.ArrayCallback (Ops Trail Event)
open Observation (exit)
variable {S F A : Type}

def includeHeap (x : Linear.Code (Store S) A) : Code S F A := Linear.Port.includeCode heap x

def Account (body : Body S F) (h : Store S) (x : Code S F A) (obs : Option (A × Store S)) :=
  ∀ (log : List Event) a t, (∃ seen, Runs (machine body) x ⟨h,log⟩ a ⟨t,seen⟩) ↔ obs = some (a,t)

def Change (body : Body S F) (h : Store S) (x : Code S F Unit) (obs : Option (Store S)) :=
  ∀ (log : List Event) t, (∃ seen, Runs (machine body) x ⟨h,log⟩ () ⟨t,seen⟩) ↔ obs = some t

variable {B : Type} {body : Body S F} {fn : F} {ops : Ops S}
  {h : Store S} {x : Code S F A} {a : A} {obs : Option (A × Store S)}

theorem Account.invoke (ok : Implements body fn ops) (r : Profile.Input) (limit : Nat) :
    Account body h (Entry.invoke fn ops r limit) (Objects.ArrayCallback.invoke ops h r limit) :=
  fun _ _ _ => invoke_result ok

theorem Account.localStep {p : Linear.Code (Store S) A} (law : Linear.effect p h = obs) :
    Account body h (includeHeap p) obs := by
  intro log a t
  rw [← law]
  constructor
  · rintro ⟨seen,full⟩
    obtain ⟨u,ok,eq⟩ := Linear.Port.runs.mp full
    have same : t = u := congrArg Profile.State.heap eq
    exact same.symm ▸ ok
  · intro ok
    exact ⟨log,Linear.Port.runs.mpr ⟨t,ok,rfl⟩⟩

theorem Account.pure : Account body h (.done a) (some (a,h)) := by
  intro log u t
  constructor
  · rintro ⟨seen,ran⟩; cases ran; rfl
  · intro eq; cases eq; exact ⟨_,.done⟩

theorem Account.blocked (why : String) : Account body h (.blocked why : Code S F A) none := by
  intro log u t
  constructor
  · rintro ⟨seen,ran⟩; cases ran
  · intro no; cases no

theorem Account.bind {k : A → Code S F B} {next : A × Store S → Option (B × Store S)}
    (left : Account body h x obs)
    (right : ∀ a t, Account body t (k a) (next (a,t))) :
    Account body h (x.bind k) (obs.bind next) := by
  intro log b t
  rw [Objects.Assign.bind_some_iff]
  constructor
  · rintro ⟨seen,ran⟩
    obtain ⟨v,⟨u,ls⟩,first,last⟩ := Runs.bind_iff.mp ran
    exact ⟨(v,u),(left log v u).mp ⟨ls,first⟩,(right v u ls b t).mp ⟨seen,last⟩⟩
  · rintro ⟨⟨v,u⟩,first,last⟩
    obtain ⟨ls,first⟩ := (left log v u).mpr first
    obtain ⟨seen,last⟩ := (right v u ls b t).mpr last
    exact ⟨seen,first.bind last⟩

theorem Account.thenDo {k : A → Code S F Unit} {next : A × Store S → Option (Store S)}
    (left : Account body h x obs)
    (right : ∀ a t, Change body t (k a) (next (a,t))) :
    Change body h (x.bind k) (obs.bind next) := by
  intro log t
  rw [Objects.Assign.bind_some_iff]
  constructor
  · rintro ⟨seen,ran⟩
    obtain ⟨v,⟨u,ls⟩,first,last⟩ := Runs.bind_iff.mp ran
    exact ⟨(v,u),(left log v u).mp ⟨ls,first⟩,(right v u ls t).mp ⟨seen,last⟩⟩
  · rintro ⟨⟨v,u⟩,first,last⟩
    obtain ⟨ls,first⟩ := (left log v u).mpr first
    obtain ⟨seen,last⟩ := (right v u ls t).mpr last
    exact ⟨seen,first.bind last⟩

end JsProof.Flow.Callback.Entry
