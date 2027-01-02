import FlowClassRegExpClosureTerm

/-! Compile body operations independently, including captured binding writes, descriptor changes, ordinary Set and conditional failure. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpClosures.ClosureFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Gate (receiving changed)
open StringScripts (World State getter proto)
open StringScripts.StringFlow (Code V OutcomeCode fire fires allocate raise)
open StringCast.CastFlow (loadPlan loadPlan_iff)
open RegExpMatch.AccessFlow (load load_effect path path_effect resolves assign assign_effect assigned)
open RegExpCursor.CursorFlow (protect protect_effect locked_iff)
open RegExpProtocol.ProtocolFlow (observe observe_iff)
open RegExpArray.ArrayFlow (create_effect)
open RegExpIterator (functionPrototype)
open Values (Datum Text)

def returned : OutcomeCode V := .done (.normal .undef)

def command (a : Activation) : Action → OutcomeCode V
  | .assign name x => .read fun h => fetch (localVar h name) fun _ =>
    (value a x).bind (updateLocal name)
  | .store b k x => .read fun h => fetch (b.id a h) fun i =>
    (value a x).bind fun v => (assign i k v).bind fun _ => returned
  | .bump name => bump name
  | .disable name => .read fun h => fetch (Base.id a h (.named name)) fun i =>
    (protect i).bind fun _ => returned
  | .failIf name d => .read fun h => fetch (localVar h name) fun
    | .primitive v => if Harness.strict v d then raise else returned
    | _ => .blocked "expected primitive binding"

theorem command_effect (a c h) : effect (command a c) h = action a h c := by
  cases c with
  | assign name x =>
    rw [command,effect,action]
    apply Reads.visit
    intro _
    apply receiving (value_effect a x h)
    intros
    rfl
  | store b k x =>
    rw [command,effect,action]
    apply Reads.visit
    intro i
    apply receiving (value_effect a x h)
    intro v t
    dsimp only
    apply changed (assign_effect i k v t)
    intros
    rfl
  | bump name => exact bump_effect name h
  | disable name =>
    rw [command,effect,action]
    apply Reads.visit
    intro i
    apply changed (protect_effect i h)
    intros
    rfl
  | failIf name d =>
    rw [command,effect,action]
    apply Reads.visit
    intro v
    cases v with
    | primitive v =>
      dsimp only
      cases Harness.strict v d <;> rfl
    | _ => rfl

theorem action_iff {a c h out t} :
    Runs machine (command a c) h out t ↔ Acted a h c (out,t) := by
  rw [Flow.Linear.runs_iff,command_effect]
  refine ⟨acted,?_⟩
  have complete {c result} (done : Acted a h c result) : action a h c = some result := by
    cases done with
    | assign read rhs _ =>
      rw [action,read,Option.bind_eq_bind,Option.bind_some,rhs]
      rfl
    | store ref rhs put =>
      rw [action,ref,Option.bind_eq_bind,Option.bind_some,rhs,Option.bind_eq_bind,Option.bind_some]
      dsimp only
      rw [assigned.mpr put]
      rfl
    | bump hit => rw [action,hit]; rfl
    | disable obj locked =>
      rw [action,obj,Option.bind_eq_bind,Option.bind_some,locked_iff.mpr locked]
      rfl
    | failIf found => rw [action,found]; rfl
  exact complete

end JsProof.Test262.RegExpClosures.ClosureFlow
