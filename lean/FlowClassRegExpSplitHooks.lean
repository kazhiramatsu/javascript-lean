import FlowClassRegExpSplitSetter
import FlowClassLinearFallback
import Test262RegExpSplitHooks

/-! Check receiver, method identity and arity before triggering a
    lastIndex hook. Getter calls on result objects use the live registry. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSplitDynamic.SplitFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving changed)
open Flow.Linear.Commands (receipt)
open StringScripts (World State proto)
open StringScripts.StringFlow (V Code OutcomeCode fire fires allocate raise)
open RegExpClosures (write localVar read_back)
open RegExpMatch.AccessFlow (path path_effect resolves)
open Values (Text Datum)

open StringScripts (user)
open Flow.OrdinaryAccess (Dispatcher Dispatches)

def missing : OutcomeCode V := .done (.throwValue .undef)

def asHook (p : OutcomeCode V) := Flow.Linear.onBlocked p missing

theorem asHook_effect (p h) :
    effect (asHook p) h = some ((effect p h).getD (unsupported h)) := by
  rw [asHook,Flow.Linear.onBlocked,effect,Flow.Linear.resume_effect]
  cases effect p h <;> rfl

def setHook (b : Machine) (i : ObjectId) : Dispatcher State Empty Empty := fun fn self args =>
  if self = .object i ∧ b.writeId i = some fn then
    match b.set,args with
    | some x,[v] => asHook (writeCursor v x)
    | _,_ => missing
  else missing

theorem sets (b i) : Dispatches machine (setHook b i) (b.write i) := by
  intro fn self args h out t
  rw [Flow.Linear.runs_iff]
  dsimp only [setHook,Machine.write]
  by_cases valid : self = .object i ∧ b.writeId i = some fn
  · rw [ite_eq_left valid,ite_eq_left valid]
    cases b.set with
    | none => rfl
    | some x =>
      match args with
      | [v] => dsimp only; rw [asHook_effect,write_effect]
      | [] | _ :: _ :: _ => rfl
  rw [ite_eq_right valid,ite_eq_right valid]
  rfl

def getHook (b : Machine) (i : ObjectId) : Dispatcher State Empty Empty := fun fn self args =>
  match args with
  | [] =>
    if self = .object i then
      if b.readId i = some fn then
        match b.get with
        | some act => asHook (readCursor act)
        | none => missing
      else missing
    else .read fun h =>
      match user h fn with
      | some ⟨none,.raise⟩ => raise
      | _ => missing
  | _ => missing

theorem gets (b i) : Dispatches machine (getHook b i) (b.read i) := by
  intro fn self args h out t
  rw [Flow.Linear.runs_iff]
  cases args with
  | cons => rfl
  | nil =>
    dsimp only [getHook,Machine.read]
    by_cases here : self = .object i
    · rw [ite_eq_left here,ite_eq_left here]
      by_cases valid : b.readId i = some fn
      · rw [ite_eq_left valid,ite_eq_left valid]
        cases b.get with
        | none => rfl
        | some act => dsimp only; rw [asHook_effect,read_effect]
      rw [ite_eq_right valid,ite_eq_right valid]
      rfl
    rw [ite_eq_right here,ite_eq_right here,effect]
    cases user h fn with
    | none => rfl
    | some body =>
      obtain ⟨log,result⟩ := body
      cases log <;> cases result <;> rfl

end JsProof.Test262.RegExpSplitDynamic.SplitFlow
