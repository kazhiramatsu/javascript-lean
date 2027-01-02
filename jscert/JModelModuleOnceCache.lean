import JModelModulePlanned
import FlowClassEvents
import Test262DynamicOnce

/-!
Separate the first evaluation from the stream of host publications.
Every response carries its original client and import index. Concatenating
response lists exposes the exact intermediate cache. Once loaded, even an
unavailable replacement evaluator cannot prevent reuse of that record.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.OnceCache
open Test262 Test262.DynamicOnce
open Flow
open Flow.Linear (machine Code)
variable {A : Type} {s t : Cache A} {action : Option A} {p : Client} {name : String}
  {k : Profile} {w : World} {xs ys : List Address} {events : List (Address × Async.Outcome)}

def one (p : Client) (name : String) (action : Option A) (a : Address) :
    Code (Cache A) (Address × Async.Outcome) :=
  .action (fun s => (publish p name action s a).map Prod.swap) "unavailable module publication"

theorem one_iff {a event} : Runs machine (one p name action a) s event t ↔
    publish p name action s a = some (t,event) := by
  rw [one,Runs.action_iff]
  cases publish p name action s a with
  | none => simp
  | some pair => rcases pair with ⟨cache,ev⟩; simp [Prod.swap,and_comm]

def Deliver (p : Client) (name : String) (action : Option A) (s : Cache A) (xs : List Address)
    (events : List (Address × Async.Outcome)) (t : Cache A) :=
  Runs machine (Events.compile (one p name action) xs) s events t

theorem append_iff : Deliver p name action s (xs ++ ys) events t ↔
    ∃ first mid last, Deliver p name action s xs first mid ∧ Deliver p name action mid ys last t ∧
      events = first ++ last := Events.append

theorem deliver_iff : Deliver p name action s xs events t ↔
    subsequent p name action s xs = some (t,events) := by
  unfold Deliver
  induction xs generalizing s events with
  | nil => simp [Events.compile,Runs.done_iff,subsequent,eq_comm,and_comm]
  | cons x xs ih =>
    rw [Events.cons,subsequent]
    constructor
    · rintro ⟨event,mid,rest,run,more,rfl⟩
      exact Objects.Assign.bind_some_iff.mpr ⟨_,one_iff.mp run,
        Objects.Assign.bind_some_iff.mpr ⟨_,ih.mp more,rfl⟩⟩
    · intro h
      obtain ⟨⟨mid,event⟩,head,h⟩ := Objects.Assign.bind_some_iff.mp h
      obtain ⟨⟨cache,rest⟩,tail,eq⟩ := Objects.Assign.bind_some_iff.mp h
      cases eq
      exact ⟨_,_,_,one_iff.mpr head,ih.mpr tail,rfl⟩

theorem unchanged (ok : Modules.Parse.ascii p.path = some name) (v : A) (action : Option A)
    (xs : List Address) :
    Deliver p name action (loaded v) xs (xs.map reply) (loaded v) :=
  deliver_iff.mpr (repeatable ok action v xs)

def Eval (k : Profile) (name : String) (p : Client) (w : World) :=
  ModulePlanned.Executed (model (before p.property k)) [body k name p] name w

theorem eval_iff : Eval k name p w ↔ execute k name p = some w :=
  ModulePlanned.executed_iff

theorem drain_iff (ran : Eval k name p w) {out : Cache World} :
    Deliver p name (some w) (loaded w) xs events out ↔
      drain k name p xs = some (out,events) := by
  rw [deliver_iff,drain]
  dsimp only
  rw [eval_iff.mp ran,first_evaluation rfl]
  rfl

end JsProof.JSCert.Registered.OnceCache
