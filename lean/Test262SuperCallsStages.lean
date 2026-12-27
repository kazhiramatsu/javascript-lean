import Test262SuperCallsFailure

/-!
Independent order and state checks for the admitted exceptional calls.
The duplicate attempt allocates another object and cannot overwrite this.
The unconstructible parseInt path retains the argument assignment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SuperCalls
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open SuperErrors (Expected)
open JsProof.Test262.Runtime (Lexeme)

def twice := derived SuperErrors.initial (.given []) .empty
def bound := (twice.plan.run twice.heap).2
def repeated := (twice.plan.run bound).2

theorem duplicate_effects :
    Failure.duplicate.tries = some twice ∧
    twice.Constructed twice.heap.nodes.length bound ∧
    twice.plan.Executes bound (.stopped .bindThis .reference,repeated) ∧
    twice.plan.construct bound twice.plan.parent [] twice.plan.target =
      (.ok bound.nodes.length,repeated) ∧
    bound.nodes.length ≠ twice.heap.nodes.length ∧
    ObjectBox.lookup repeated Delete.thisName = some (.object twice.heap.nodes.length) ∧
    repeated.nodes.length = bound.nodes.length + 1 :=
  ⟨rfl,constructed_iff.mp rfl,executes_iff.mp rfl,rfl,by decide,rfl,rfl⟩

def required (site : Failure) := site.tries.getD twice

theorem arg_throws :
    let e := required .argument
    let thrown := e.thrown.getD .undef
    Failure.argument.tries = some e ∧ e.thrown = some thrown ∧
      e.plan.Executes e.heap (.stopped .arguments (.raised thrown),e.heap) ∧
      (e.plan.run e.heap).1.invoked = false :=
  ⟨rfl,rfl,executes_iff.mp rfl,rfl⟩

theorem parent_throws :
    let e := required .construction
    let thrown := e.thrown.getD .undef
    let after := (e.plan.run e.heap).2
    Failure.construction.tries = some e ∧ e.thrown = some thrown ∧
      e.plan.Executes e.heap (.stopped .construct (.raised thrown),after) ∧
      (e.plan.run e.heap).1.invoked = true ∧ after.nodes.length = e.heap.nodes.length + 1 ∧
      ObjectBox.lookup after Delete.thisName = none :=
  ⟨rfl,rfl,executes_iff.mp rfl,rfl,rfl,rfl⟩

theorem before_validation :
    let e := required .invalid
    let fn := SuperErrors.initial.nodes.length
    let after := put e.heap "evaluatedArg" (flag true)
    Failure.invalid.tries = some e ∧ e.plan.parse = some fn ∧
      e.plan.lookup e.heap = (.ok fn,e.heap) ∧ e.plan.constructor fn = false ∧
      ObjectBox.lookup e.heap "evaluatedArg" = some (flag false) ∧
      ObjectBox.lookup after "evaluatedArg" = some (flag true) ∧
      e.plan.Executes e.heap (.stopped .invalid .type,after) ∧
      (e.plan.run e.heap).1.invoked = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,executes_iff.mp rfl,rfl⟩
end JsProof.Test262.SuperCalls
