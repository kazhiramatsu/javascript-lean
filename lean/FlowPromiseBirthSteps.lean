import FlowPromiseBirthConstruct
import FlowClassEvents
import Test262PromiseBirthFlow

/-! Each action observes its own expected exception. The following
constructor sees the state after the previous executor or getter. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseBirthComposition
open PromiseBirth
open Objects (ObjectId Key)
open GeneratorMeta (Store key)
open Flow.Linear
open Flow.Linear.Query (eval)

def action (strict : Bool) (a : Action) : Code State Receipt :=
  .read fun s => (isolate () (attempt strict s a.request)).bind fun out =>
    .write out.1.after <|
      insist (decide (out.1.event.failure = a.expected)) (.done out.1)

theorem action_iff (strict : Bool) (a : Action) (s t : State) (r : Receipt) :
    Flow.Runs machine (action strict a) s r t ↔
      Construct strict s a.request r ∧ r.event.failure = a.expected ∧ t = r.after := by
  rw [action,runs_iff,effect,sequence,isolate_eq,Query.result,attempt_eq,← construct_iff]
  cases construct strict s a.request with
  | none => exact ⟨(fun h => nomatch h),fun h => nomatch h.1⟩
  | some p =>
    dsimp only [Option.map,Option.bind_eq_bind,Option.bind,effect]
    by_cases matched : p.event.failure = a.expected
    · rw [decide_eq_true matched]
      constructor
      · intro h; cases h; exact ⟨rfl,matched,rfl⟩
      · rintro ⟨e,_,rfl⟩; cases e; rfl
    · rw [decide_eq_false matched]
      constructor
      · intro h; cases h
      · rintro ⟨e,h,_⟩; cases e; exact False.elim (matched h)

def History (strict : Bool) (s : State) (xs : List Action) (t : PromiseBirth.Result) :=
  Flow.VM.Trace expansion (Flow.VM.start (Flow.Events.compile (action strict) xs) s)
    (Flow.VM.start (.done t.history) t.final)

theorem history_iff (strict : Bool) (s : State) (xs : List Action) (t : PromiseBirth.Result) :
    History strict s xs t ↔ Steps strict s xs t := by
  rw [History,Flow.VM.execution_iff]
  constructor
  · induction xs generalizing s t with
    | nil => cases t; intro h; cases h; exact .done
    | cons x xs ih =>
      rw [Flow.Events.cons]
      obtain ⟨last,log⟩ := t
      rintro ⟨r,mid,tail,one,rest,eq⟩
      obtain ⟨ok,same,rfl⟩ := (action_iff ..).mp one
      change log = _ at eq
      subst log
      exact .next ok same (ih r.after ⟨last,tail⟩ rest)
  · intro h
    induction h with
    | done => exact .done
    | next one eq _ ih =>
      exact Flow.Events.cons.mpr ⟨_,_,_,(action_iff ..).mpr ⟨one,eq,rfl⟩,ih,rfl⟩

theorem append (strict : Bool) (s : State) (xs ys : List Action) (t : PromiseBirth.Result) :
    History strict s (xs ++ ys) t ↔
      ∃ u v, History strict s xs u ∧ History strict u.final ys v ∧
        t.history = u.history ++ v.history ∧ t.final = v.final := by
  rw [History,Flow.Events.trace_append]
  constructor
  · rintro ⟨xs,mid,ys,a,b,h⟩; exact ⟨⟨mid,xs⟩,⟨_,ys⟩,a,b,h,rfl⟩
  · rintro ⟨u,v,a,b,h,eq⟩; rw [eq]; exact ⟨_,_,_,a,b,h⟩

end JsProof.Test262.PromiseBirthComposition
