import FlowClassRegExpAliasIdentity

/-! Discard the result of an expression statement, retaining its state.
    For a property operation the selected variable supplies its receiver. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCompileAlias.AliasFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Flow.Recompile (Same storage)
open StringScripts.StringFlow (V fire fires)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpMatch.AccessFlow (checked)
open RegExpRecompile (Machine method optional)
open RegExpRecompile.ChangeFlow (Plan Policy Schedule Session)
variable {m n t : Machine}
open RegExpRecompile.ChangeFlow (read_iff argumentPlan argument_iff argument_again
  apply_iff call_iff respects build build_iff build_again command_iff command_again follows)

def statement (policy : Policy) : Statement → Plan Unit
  | .assign k x => assignment k x
  | .same x k => compare x k
  | .action k a => (objectBinding k).bind fun i =>
      RegExpRecompile.ChangeFlow.command policy k i (.action a)
  | .evaluate x => (expression x).bind fun _ => .done ()

theorem statement_iff {c} :
    Runs machine (statement .checked c) m () t ↔ step m c = some t := by
  cases c with
  | assign => exact assignment_iff
  | same => exact compare_iff
  | action k a =>
    rw [statement,Runs.bind_iff,step,Option.bind_eq_bind,Assign.bind_some_iff]
    constructor
    · rintro ⟨_,u,first,next⟩
      obtain ⟨hit,eq⟩ := object_iff.mp first
      subst u
      exact ⟨_,current_iff.mpr hit,command_iff.mp next⟩
    rintro ⟨v,hit,run⟩
    cases v with
    | object => exact ⟨_,_,object_iff.mpr ⟨located hit,rfl⟩,command_iff.mpr run⟩
    | _ => cases run
  | evaluate x =>
    rw [statement,Runs.bind_iff,step,Option.bind_eq_bind,Assign.bind_some_iff]
    constructor
    · rintro ⟨_,_,first,last⟩
      cases last
      exact ⟨_,expression_iff.mp first,rfl⟩
    rintro ⟨⟨_,_⟩,first,last⟩
    cases last
    exact ⟨_,_,expression_iff.mpr first,.done⟩

theorem observed {c} (hit : Runs machine (statement .observed c) m () t) : Step m c t := by
  cases c with
  | assign => exact .assign (assigned (assignment_iff.mp hit))
  | same => exact .same (identical (compare_iff.mp hit))
  | action =>
    obtain ⟨_,u,first,next⟩ := Runs.bind_iff.mp hit
    obtain ⟨slot,eq⟩ := object_iff.mp first
    subst u
    exact .action slot (follows next)
  | evaluate =>
    obtain ⟨_,_,first,last⟩ := Runs.bind_iff.mp hit
    cases last
    exact .evaluate (evaluated (expression_iff.mp first))

theorem again (eq : Same m n) {c} (hit : Step m c t) :
    ∃ u, Runs machine (statement .observed c) n () u ∧ Same t u := by
  cases hit with
  | assign result => exact assignment_again eq result
  | same result => exact compare_again eq result
  | action slot seen =>
    obtain ⟨_,run,last⟩ := command_again eq seen
    exact ⟨_,.bind (object_iff.mpr ⟨move eq slot,rfl⟩) run,last⟩
  | evaluate seen =>
    obtain ⟨_,first,last⟩ := expression_again eq seen
    exact ⟨_,.bind first .done,last⟩

end JsProof.Test262.RegExpCompileAlias.AliasFlow
