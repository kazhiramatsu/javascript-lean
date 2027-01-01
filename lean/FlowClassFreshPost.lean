import FlowClassFreshSelect

/-! Only a normal completion can enter a follow-up read or call.
    An abrupt result retains the effect of the original call. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.FreshFlow
open Values Objects Fresh
open Flow (Runs)
open Flow.Effect (Implements)
open ClassFlow (ProgramStep)

abbrev AnswerStep := Task (Objects.Completion V)

def asObject (a : Fresh.Atom) (k : ObjectId → AnswerStep) := (object a).bind k

theorem asObject_iff {k : ObjectId → AnswerStep}
    {f : ObjectId → Flow.Effect.Step World (Objects.Completion V)}
    (a : Fresh.Atom) (more : ∀ id, Implements machine (k id) (f id)) :
    Implements machine (asObject a k) (fun w => do
      let (.object id,next) ← a.eval w | Option.none
      f id next) := by
  intro w out t
  dsimp only [asObject]
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨id,u,base,rest⟩
    rw [object_iff.mp base]
    exact (more id).mp rest
  · intro ok
    obtain ⟨⟨v,u⟩,base,rest⟩ := splitBind ok
    cases v with
    | object id => exact ⟨id,u,object_iff.mpr base,(more id).mpr rest⟩
    | _ => cases rest

def readValue (id : ObjectId) (key : String) : AnswerStep :=
  (member id key).bind fun v => .done (.normal v)

theorem readValue_iff (id : ObjectId) (key : String) :
    Implements machine (readValue id key)
      (fun w => do return (.normal (← getValue w id key),w)) := by
  intro w out t
  dsimp only [readValue]
  rw [member_bind]
  constructor
  · rintro ⟨v,found,ok⟩
    cases ok
    rw [found]; rfl
  · intro ok
    obtain ⟨v,found,ok⟩ := splitBind ok
    cases ok
    exact ⟨_,found,.done⟩

def hidden (v : V) (k : ObjectId → Closure → AnswerStep) : AnswerStep :=
  match v with
  | .object id => fetch (fun w => lookup id w.functions) fun fn =>
    if fn.item.hidden && fn.item.role == .method then k id fn
    else .blocked "method is not private"
  | _ => .blocked "expected a method object"

def post (p : Fresh.Post) : Objects.Completion V → AnswerStep
  | .normal v =>
    match p with
    | .none => .done (.normal v)
    | .read key => hidden v fun id _ => readValue id key
    | .call arg => hidden v fun _ fn => asObject arg fun r => primitive fn r []
  | other => .done other

theorem post_iff (p : Fresh.Post) (out : Objects.Completion V) :
    Implements machine (post p out) (fun w => p.complete (out,w)) := by
  intro w x t
  cases out with
  | normal v =>
    cases p with
    | none => exact Implements.done _
    | read key | call arg =>
      cases v with
      | object id =>
        dsimp only [post,hidden,fetch,Fresh.Post.complete]
        rw [Runs.read_iff]
        cases lookup id w.functions with
        | none => exact Implements.blocked _
        | some fn =>
          dsimp only [choose,Option.bind_eq_bind,Option.bind_some,guard]
          cases (fn.item.hidden && fn.item.role == .method) with
          | false => exact Implements.blocked _
          | true =>
            rw [ite_eq_left rfl,ite_eq_left rfl]
            dsimp only [pure,Option.bind_some]
            first
            | exact readValue_iff id key
            | exact asObject_iff (f := fun r next => Fresh.primitive next fn r [])
                arg (fun r => primitive_iff fn r [])
      | _ => exact Implements.blocked _
  | _ => exact Implements.done _

end JsProof.Test262.Classes.FreshFlow
