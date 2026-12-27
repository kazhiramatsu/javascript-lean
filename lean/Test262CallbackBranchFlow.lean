import Test262CallbackBranchRead

/-! A direct execution judgment for callback control flow. Boolean guards
may read accessor properties and change the heap. The chosen branch
starts in that heap. A return or throw prevents the remaining statements
from taking effect. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.BranchScripts
open Objects CallbackScripts

inductive Runs (f : Frame) : Realm → Body → Flow → Realm → Prop where
  | actions : effects f h items = some t → Runs f h (.actions items) none t
  | finish {result : Return} : result.eval f h = some (value,t) → Runs f h (.finish result) (some value) t
  | yes {test : CallbackScripts.Formula} : test.eval f h = some (v,u) → ArrayCallback.truth v = true →
      Runs f u first flow t → Runs f h (.branch test first second) flow t
  | no {test : CallbackScripts.Formula} : test.eval f h = some (v,u) → ArrayCallback.truth v = false →
      Runs f u second flow t → Runs f h (.branch test first second) flow t
  | next : Runs f h first none u → Runs f u rest flow t → Runs f h (.seq first rest) flow t
  | exit : Runs f h first (some result) t → Runs f h (.seq first rest) (some result) t

variable {f : Frame} {h t : Realm} {flow : Flow} {code : Body}

theorem Runs.result (steps : Runs f h code flow t) : code.eval f h = some (flow,t) := by
  induction steps with
  | actions done => rw [Body.eval,done]; rfl
  | finish done => rw [Body.eval,done]; rfl
  | yes ok positive _ ih => rw [selects ok,ite_eq_left positive,ih]
  | no ok negative _ ih => rw [selects ok,negative]; exact ih
  | next _ _ first rest => rw [falls_through first,rest]
  | exit _ first => exact exits first _

theorem of_eval (done : code.eval f h = some (flow,t)) : Runs f h code flow t := by
  induction code generalizing h flow t with
  | actions items =>
    rw [Body.eval] at done
    obtain ⟨_,hit,eq⟩ := Assign.map_some done
    cases eq
    exact .actions hit
  | finish result =>
    rw [Body.eval] at done
    obtain ⟨⟨value,u⟩,hit,eq⟩ := Assign.map_some done
    cases eq
    exact .finish hit
  | branch test first second ih₁ ih₂ =>
    rw [Body.eval] at done
    obtain ⟨⟨v,u⟩,read,tail⟩ := Assign.bind_some_iff.mp done
    dsimp only at tail
    cases found : ArrayCallback.truth v with
    | true => rw [ite_eq_left found] at tail; exact .yes read found (ih₁ tail)
    | false => rw [found] at tail; exact .no read found (ih₂ tail)
  | seq first rest ih₁ ih₂ =>
    rw [Body.eval] at done
    obtain ⟨⟨pending,u⟩,ran,after⟩ := Assign.bind_some_iff.mp done
    cases pending with
    | none => exact .next (ih₁ ran) (ih₂ after)
    | some value => cases after; exact .exit (ih₁ ran)

theorem eval_iff : code.eval f h = some (flow,t) ↔ Runs f h code flow t :=
  ⟨of_eval,Runs.result⟩

theorem Runs.deterministic {x y : Flow} {u : Realm}
    (a : Runs f h code x t) (b : Runs f h code y u) : x = y ∧ t = u := by
  have eq : (x,t) = (y,u) := Option.some.inj (a.result.symm.trans b.result)
  cases eq
  exact ⟨rfl,rfl⟩

def Executed (code : Callback) (h : Realm) (id : ObjectId) (call : ArrayCallback.Invocation)
    (result : Outcome State V) : Prop :=
  ∃ flow, Runs ⟨code.params,call⟩ (SearchEffects.note h id call.thisArg) code.body flow result.2 ∧
    flow.getD (.normal .undef) = result.1

theorem callback_iff {callback : Callback} {id : ObjectId} {call : ArrayCallback.Invocation}
    {result : Outcome State V} :
    callback.run h id call = some result ↔ Executed callback h id call result := by
  obtain ⟨r,u⟩ := result
  constructor
  · intro ok
    obtain ⟨⟨pending,t⟩,done,eq⟩ := Assign.map_some ok
    cases eq
    exact ⟨pending,of_eval done,rfl⟩
  · rintro ⟨pending,steps,eq⟩
    rw [Callback.run]
    dsimp only
    rw [steps.result]
    exact congrArg some (Prod.ext eq rfl)

end JsProof.Test262.BranchScripts
