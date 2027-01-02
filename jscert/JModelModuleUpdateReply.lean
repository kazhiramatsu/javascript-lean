import JModelModuleAwaitLiteral
import JModelModuleUpdateProvider

/-!
A literal creates a capability before the requested module starts. A
later reaction consumes exactly the matching event. The continuation
can only enter the second request through the provider's default.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.UpdateReply
open Test262 Test262.DynamicUpdate
open DynamicActive (Batch)
open DynamicActiveComposition (capability capability_eq)
open Flow (Runs)
open Flow.Linear (effect machine)
open UpdateOpen
variable {p : Provider} {s : First} {i : Nat} {b a : Batch} {path : Values.Text}
  {early : Bool} {value out : Async.Outcome}

def Request (b : Batch) (path : Values.Text) (i : Nat) (a : Batch) :=
  Runs machine (capability (.literal path) false) ((),b) i ((),a)

theorem request_iff : Request b path i a ↔
    DynamicActive.capability (.literal path) ⟨false,false⟩ b = some (i,a) := by
  rw [Request,Flow.Linear.runs_iff,capability_eq,DynamicActive.dispatched]
  cases DynamicActive.submit (.literal path) b
  exact ⟨fun eq => by cases eq; rfl,fun eq => by cases eq; rfl⟩

def Enter (p : Provider) (s : First) (b : Batch) (i : Nat) (a : Batch) :=
  Member p.db p.name "default" s.locals p.handle ∧ Request b p.path i a

theorem enter_iff : Enter p s b i a ↔ enter p s b = some (i,a) := by
  rw [Enter,member_iff,request_iff,enter]
  constructor
  · rintro ⟨held,req⟩
    refine Objects.Assign.bind_some_iff.mpr ⟨_,held,?_⟩
    dsimp only
    rw [decide_eq_true (show p.handle = p.handle from rfl)]
    exact Objects.Assign.bind_some_iff.mpr ⟨(),rfl,req⟩
  · intro h
    obtain ⟨m,held,h⟩ := Objects.Assign.bind_some_iff.mp h
    cases m with
    | raised => cases h
    | value v =>
      obtain ⟨_,ok,req⟩ := Objects.Assign.bind_some_iff.mp h
      have eq : v = p.handle := of_decide_eq_true (DynamicArgument.guard_ok ok)
      subst v
      exact ⟨held,req⟩

def Reply (a : Batch) (i : Nat) (early : Bool) (v out : Async.Outcome) (b : Batch) :=
  Runs machine (AwaitLiteral.publish i early v AwaitLiteral.receive) ((),a) out ((),b)

theorem reply_eq :
    effect (AwaitLiteral.publish i early value AwaitLiteral.receive) ((),a) =
      (reply a i early value).map (fun r => (r.2,(),r.1)) := by
  rw [AwaitLiteral.publish_eq,reply]
  cases DynamicStreams.rendezvous a.tasks i early () value with
  | none => rfl
  | some t =>
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [AwaitLiteral.receive,effect]
    dsimp only
    cases t.queue with
    | nil => rfl
    | cons item rest => cases item; cases rest <;> rfl

theorem reply_iff : Reply a i early value out b ↔ reply a i early value = some (b,out) := by
  rw [Reply,Flow.Linear.runs_iff,reply_eq]
  cases reply a i early value with
  | none => exact ⟨fun h => (nomatch h),fun h => nomatch h⟩
  | some pair =>
    cases pair
    exact ⟨fun eq => by cases eq; rfl,fun eq => by cases eq; rfl⟩

end JsProof.JSCert.Registered.UpdateReply
