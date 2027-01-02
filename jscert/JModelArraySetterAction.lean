import JModelArraySetterCapture

/-! Evaluate reference, key and assigned expression before dispatch.
Other getter commands retain the existing SearchEffects VM. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArraySetterVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence insist runs_iff effect_of_implements)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)
open Test262.SetterScripts (V Realm Registry Machine State)
open Test262.SearchEffects.HookFlow (Code ResultCode)
variable {entries : Registry} {h t u : Realm} {i : ObjectId} {k : Key} {v : V}

open Test262.SearchEffects (Action)
open Test262.SearchEffects.HookFlow (term term_effect finish)
open Flow.ObjectEffect (next)

def action (entries : Registry) : Action → ResultCode Unit
  | .write a key b => (term a).bind fun
    | .object i => .read fun t => fetch (key.eval (SearchEffects.project t)) fun k =>
      (term b).bind fun v => (store entries i k v).bind fun _ => finish
    | _ => .blocked "setter base is not an object"
  | other => SearchEffects.HookFlow.action other

theorem action_effect (entries a h) :
    effect (action entries a) h = SetterScripts.action entries h a := by
  cases a with
  | write a key b =>
    rw [action,SetterScripts.action]
    apply receiving (term_effect a h)
    intro x t
    cases x with
    | object i =>
      rw [effect]
      apply Reads.visit
      intro k
      apply receiving (term_effect b t)
      intro v u
      apply Flow.Linear.Gate.changed (store_effect entries i k v u)
      intro _
      rfl
    | _ => rfl
  | _ => rw [action,SetterScripts.action,SearchEffects.HookFlow.action_effect] <;>
           (intro _ _ _ eq; cases eq)

theorem written {a key b} {out : Objects.Completion Unit} :
    Runs machine (action entries (.write a key b)) h out t ↔
    ∃ i start k x ready, Runs machine (term a) h (.object i) start ∧
      key.eval (SearchEffects.project start) = some k ∧
      Runs machine (term b) start x ready ∧ Runs machine (store entries i k x) ready () t ∧
      out = .normal () := by
  rw [runs_iff,action_effect,SetterScripts.action]
  constructor
  · intro ok
    obtain ⟨⟨base,start⟩,hit,more⟩ := Assign.bind_some_iff.mp ok
    cases base with
    | object i =>
      obtain ⟨k,index,rest⟩ := Assign.bind_some_iff.mp more
      obtain ⟨⟨v,ready⟩,rhs,last⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨after,write,eq⟩ := Assign.bind_some_iff.mp last
      cases eq
      refine ⟨_,_,_,_,_,?_,index,?_,stored.mpr write,rfl⟩
      · rw [runs_iff,term_effect]; exact hit
      · rw [runs_iff,term_effect]; exact rhs
    | _ => cases more
  · rintro ⟨i,start,k,x,ready,hit,index,rhs,write,rfl⟩
    rw [runs_iff,term_effect] at hit rhs
    exact Assign.bind_some_iff.mpr ⟨_,hit,Assign.bind_some_iff.mpr ⟨_,index,
      Assign.bind_some_iff.mpr ⟨_,rhs,Assign.bind_some_iff.mpr ⟨_,stored.mp write,rfl⟩⟩⟩⟩

def actions (entries : Registry) : List Action → ResultCode Unit
  | [] => finish
  | a :: tail => next (action entries a) fun _ => actions entries tail

theorem actions_effect (entries xs h) :
    effect (actions entries xs) h = SetterScripts.actions entries h xs := by
  induction xs generalizing h with
  | nil => rfl
  | cons a tail ih =>
    rw [actions,next,SetterScripts.actions]
    apply receiving (action_effect entries a h)
    intro out t
    cases out with
    | normal => exact ih t
    | _ => rfl

end JsProof.JSCert.Registered.ArraySetterVM
