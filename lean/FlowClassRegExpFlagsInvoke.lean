import FlowClassRegExpFlagsReceiver
import FlowClassOrdinarySet

/-! A receiver expression runs after method selection. A direct flags
    property is resolved by descriptor search. An extracted getter call
    starts directly with the flag collector on the evaluated receiver. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegexpFlags.AggregateFlow
open Objects
open Values (Text Datum)
open RegExpFlags (Flag)
open Flow.Linear (machine sequence emit fetch insist expectTrue effect_of_implements Confirms)
open Flow.Linear.Gate (receiving allowed)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open StringFlags (accessor prototype)
open PrimitiveHome (key)
open Flow.OrdinaryAccess (get_iff)
open Flow.Linear renaming effect → eval

def write (f : Flag) (x : Expr) : Act Unit := .read fun h =>
  fetch h.extra.receiver fun i => (receiver x).bind fun v =>
    (Flow.OrdinaryAccess.set handler i f.key v (.object i) 3).bind fun
    | .normal true => .done ()
    | _ => .blocked "unsuccessful override"

theorem write_effect (f x h) : eval (write f x) h = (assign h f x).map receipt := by
  rw [write,eval,assign]
  apply Flow.Linear.Gate.found
  intro i
  apply Flow.Linear.Gate.value (receiver_effect x h)
  intro v t
  apply Flow.Linear.Gate.value (effect_of_implements
    (Flow.OrdinaryAccess.set_iff handles i f.key v (.object i) 3) t)
  intro result u
  rcases result with (_|_)|_|_ <;> rfl

theorem assigned_iff {h f x t} : assign h f x = some t ↔ Assigned h f x t := by
  refine ⟨assigned,?_⟩
  rintro ⟨i,v,u,target,expr,done⟩
  rw [assign,target]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [evaluated_iff.mpr expr]
  dsimp only [Option.bind_some]
  rw [Objects.set_iff.mp done]
  rfl

def create (codes : Text) : Act ObjectId :=
  (issue StringFlags.literal).bind fun i =>
    emit fun t => (i,{t with extra.scope.slots := (i,codes) :: t.extra.scope.slots})

theorem create_effect (codes h) : eval (create codes) h = some (newPattern h codes) := rfl

def invokePlan : Input → Act (Objects.Completion V)
  | .direct rx =>
    if rx.valid then (create rx.codes).bind fun i =>
      Flow.FlagSchedule.access handler accessor 3 i Strings.Protocol.flags
    else .blocked "invalid direct pattern"
  | .call x => .read fun h =>
    if h.extra.captured = some accessor then
      (receiver x).bind (Flow.FlagSchedule.run handler 3)
    else .blocked "getter was not captured"

theorem invoke_effect (x h) : eval (invokePlan x) h = invoke h x := by
  cases x with
  | direct rx =>
    rw [invokePlan,invoke]
    cases rx.valid with
    | false => rfl
    | true =>
      rw [ite_eq_left rfl,ite_eq_left rfl,sequence,create_effect]
      generalize newPattern h rx.codes = pair
      rcases pair with ⟨i,t⟩
      exact effect_of_implements
        (Flow.FlagSchedule.access_iff handles accessor 3 i Strings.Protocol.flags) t
  | call arg =>
    rw [invokePlan,eval,invoke]
    by_cases ok : h.extra.captured = some accessor
    · rw [ite_eq_left ok,ite_eq_left ok]
      apply receiving (receiver_effect arg h)
      intro v u
      exact effect_of_implements (Flow.FlagSchedule.run_iff handles 3 v) u
    rw [ite_eq_right ok,ite_eq_right ok]
    rfl

theorem invoked_iff {h x out} : invoke h x = some out ↔ Invoked h x out := by
  refine ⟨invoked,?_⟩
  intro hit
  cases hit with
  | direct valid allocation _ _ _ ran =>
    rw [invoke,ite_eq_left valid,allocation]
    exact RegExpFlags.access_iff.mpr ran
  | call saved entered ran =>
    rw [invoke,ite_eq_left saved,evaluated_iff.mpr entered]
    exact RegExpFlags.run_iff.mpr ran

end JsProof.Test262.RegexpFlags.AggregateFlow
