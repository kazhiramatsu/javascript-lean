import JModelPipeline
import FlowClassLinearScope
import FlowClassEvents
import FlowClassBatches

/-!
Generator construction and entry use a private component for the test realm.
The component persists across steps. An enclosing client retains its own
state and can observe the final realm before choosing the next operation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.AsyncMachine
open Flow Flow.Linear

variable {S W A B : Type} {s t : S} {w u : W}
  {p : Code S A} {a : A} {b : B}

abbrev Ends (p : Code S A) (s : S) (a : A) (t : S) :=
  VM.Trace expansion (VM.start p s) (VM.start (.done a) t)

theorem relation : Ends p s a t ↔ Runs machine p s a t := VM.execution_iff

theorem bind {k : A → Code S B} : Ends (p.bind k) s b t ↔
    ∃ x v, Ends p s x v ∧ Ends (k x) v b t := by
  rw [relation,Runs.bind_iff]
  exact exists_congr fun _ => exists_congr fun _ => and_congr relation.symm relation.symm

theorem unique {other : A} {v : S} (h : Ends p s a t) (k : Ends p s other v) :
    a = other ∧ t = v := by
  have eq := Option.some.inj ((Linear.trace_iff.mp h).symm.trans (Linear.trace_iff.mp k))
  cases eq
  exact ⟨rfl,rfl⟩

theorem frame (c : Cell W S) : Ends (c.embed p) w a u ↔
    ∃ z, Ends p (c.get w) a z ∧ c.put w z = u := by
  rw [relation,Cell.frame]
  exact exists_congr fun _ => and_congr relation.symm Iff.rfl

theorem preserved : Ends (Cell.right.embed p) (w,s) a (u,t) ↔
    w = u ∧ Ends p s a t := by
  rw [frame]
  constructor
  · rintro ⟨_,done,eq⟩
    cases eq
    exact ⟨rfl,done⟩
  · rintro ⟨rfl,done⟩
    exact ⟨_,done,rfl⟩

theorem continue_with {k : A → Code (W × S) B} :
    Ends ((Cell.right.embed p).bind k) (w,s) b (u,t) ↔
    ∃ x v, Ends p s x v ∧ Ends (k x) (w,v) b (u,t) := by
  rw [bind]
  constructor
  · rintro ⟨x,⟨y,v⟩,h,k⟩
    obtain ⟨rfl,localRun⟩ := preserved.mp h
    exact ⟨x,v,localRun,k⟩
  · rintro ⟨x,v,h,k⟩
    exact ⟨x,(w,v),preserved.mpr ⟨rfl,h⟩,k⟩

theorem action_iff {f : Effect.Step S A} {msg : String} :
    Ends (Plan.action f msg) s a t ↔ f s = some (a,t) := by
  rw [relation,Runs.action_iff]

theorem checked {ok : Bool} : Ends (insist ok p) s a t ↔ ok = true ∧ Ends p s a t := by
  cases ok with
  | true => exact ⟨fun h => ⟨rfl,h⟩,And.right⟩
  | false =>
    constructor
    · intro h; cases relation.mp h
    · rintro ⟨bad,_⟩; cases bad

def modify (f : S → Option S) : Code S Unit :=
  .read fun h => fetch (f h) fun v => .write v (.done ())

theorem modify_iff {f : S → Option S} : Ends (modify f) s () t ↔ f s = some t := by
  rw [relation,runs_iff,modify,effect,Linear.lookup]
  cases f s with
  | none => constructor <;> intro h <;> cases h
  | some v =>
    change some ((),v) = some ((),t) ↔ _
    constructor <;> intro h <;> cases h <;> rfl

def observe (f : S → Option A) : Code S A :=
  .read fun h => fetch (f h) Plan.done

theorem observe_iff {f : S → Option A} :
    Ends (observe f) s a t ↔ f s = some a ∧ s = t := by
  rw [relation,runs_iff,observe,effect,Linear.lookup]
  cases f s with
  | none =>
    constructor
    · intro h; cases h
    · rintro ⟨h,_⟩; cases h
  | some v =>
    change some (v,s) = some (a,t) ↔ _
    constructor
    · intro h; cases h; exact ⟨rfl,rfl⟩
    · rintro ⟨h,rfl⟩; cases h; rfl

end JsProof.JSCert.Registered.AsyncMachine
