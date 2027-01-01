import FlowClassCreateIdentity

/-! An accessor can register another closure, return a descriptor,
    record its receiver, write a local or throw after incrementing a
    counter. All of these paths start from the recorded call. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ObjectCreate.CreateFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (Brand)
open ObjectLineage (builtin objectParent functionParent mathId jsonId globalId extraPrototype)
open Flow.Linear (effect machine sequence fetch insist emit effect_of_implements)
open Flow.Linear.Commands (receipt)

def body (s : State) (self : V) (args : List V) : Body → Code Answer
  | .leaf .empty => respond s (.normal .undef)
  | .leaf (.constant v) => respond s (.normal v)
  | .leaf (.setter dest) =>
    fetch (s.update dest (args.headD .undef)) fun t => respond t (.normal .undef)
  | .factory leaf =>
    (function s (.leaf leaf)).bind fun v => .done (.normal v)
  | .descriptor entries =>
    (fields ordinary entries).bind fun o => reply s o false
  | .observe dest check =>
    (identity self check).bind fun b =>
    fetch (s.update dest (flag b)) fun t => reply t ordinary false
  | .counter dest threshold =>
    (increment s dest).bind fun pair =>
    if threshold.any (fun n => ObjectBox.strict pair.1 (num n))
      then reply pair.2 range true
      else reply pair.2 ordinary false
  | .sum => .blocked "not an accessor body"

theorem body_effect (s self args b h) :
    effect (body s self args b) h = (runBody h s self args b).map Effect.out := by
  cases b with
  | leaf leaf =>
    cases leaf with
    | setter dest =>
      rw [body,runBody]
      cases s.update dest (args.headD .undef) <;> rfl
    | _ => rfl
  | factory => rfl
  | descriptor entries =>
    rw [body,sequence,fields_effect]
    rfl
  | observe dest check =>
    rw [body,sequence,runBody]
    have seen := identity_effect self check h
    unfold Flow.Linear.Query.Reads at seen
    rw [seen]
    cases check.test h self with
    | none => rfl
    | some b =>
      dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
      cases s.update dest (flag b) <;> rfl
  | counter dest threshold =>
    rw [body,sequence,runBody]
    have change := increment_effect s dest h
    unfold Flow.Linear.Query.Reads at change
    rw [change]
    cases postInc s dest with
    | none => rfl
    | some pair =>
      rcases pair with ⟨v,t⟩
      dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
      cases threshold.any (fun n => ObjectBox.strict v (num n)) <;> rfl
  | sum => rfl

def attempt (id : ObjectId) (self : V) (args : List V) (s : State) : Code Answer :=
  fetch (s.callback id) (body s self args)

theorem attempt_effect (id self args s h) :
    effect (attempt id self args s) h =
      (s.callback id >>= runBody h s self args).map Effect.out := by
  rw [attempt]
  cases s.callback id with
  | none => rfl
  | some b => exact body_effect s self args b h

def fire : Flow.OrdinaryAccess.Dispatcher State Empty Empty := fun id self args =>
  .read fun h =>
  let s := h.extra.record (.call id self args)
  Flow.Linear.onBlocked (attempt id self args s)
    (respond {s with invalid := true} (.throwValue .undef))

theorem dispatch : Flow.OrdinaryAccess.Dispatches machine fire hooks.call := by
  intro id self args h answer t
  rw [Flow.Linear.runs_iff]
  dsimp only [fire,hooks,invoke]
  rw [effect,Flow.Linear.onBlocked,effect,Flow.Linear.resume_effect,attempt_effect]
  let s := h.extra.record (.call id self args)
  dsimp only [Option.bind_eq_bind]
  cases (s.callback id).bind (runBody h s self args) <;> rfl

end JsProof.Test262.ObjectCreate.CreateFlow
