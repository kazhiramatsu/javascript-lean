import FlowClassWithOperation
import FlowClassWithLiteral

/-! Each with-entry evaluates its object expression once. Blocks resolve
    the actual harness bindings and record failures at their catch site. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.ProxyWith.ScopeFlow
open Objects
open GeneratorMeta (V Store key flag num)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Commands (receipt)

def frame (scope : Scope) (item : Entry) : Built (enter scope item) := by
  cases item with
  | variableRef x isRecord =>
    apply (identifier scope false x).follow
    intro v
    apply (unwrap v).follow
    intro i
    cases isRecord
    · apply (result i).follow
      intro holder
      apply read.follow
      intro s
      apply (require ((s.ordinary holder).isSome || (find holder s.wrappers).isSome)).follow
      intro _
      exact result (holder::scope)
    · apply (inspectAt fun s => find i s.records).follow
      intro holder
      apply read.follow
      intro s
      apply (require ((s.ordinary holder).isSome || (find holder s.wrappers).isSome)).follow
      intro _
      exact result (holder::scope)
  | assign x obj =>
    apply (resolveAt x scope).follow
    intro ref
    apply (require ref.owner.isNone).follow
    intro _
    apply (computed (f := fun s => s.literal scope obj) (literal scope obj)
      (literal_effect scope obj)).follow
    intro i
    apply (storeRef false ref (.object i)).follow
    intro _
    exact result (i::scope)

def frames (scope : Scope) : (xs : List Entry) → Built (entries scope xs)
  | [] => result scope
  | x::xs => (frame scope x).follow fun nested => frames nested xs

def globalAt (scope : Scope) (x : String) (id : ObjectId) : Built (globalValue scope x id) := by
  apply (identifier scope false x).follow
  intro v
  exact require (decide (v = Objects.Value.object id))

def equality (a b : V) : Built (same a b) :=
  (require (decide (a = b))).follow fun _ => record (.same a)

def stmt (scope : Scope) (c : Statement) : Built (statement scope c) := by
  cases c with
  | effect op => exact executeOp scope false op
  | same a b =>
    apply (globalAt scope "assert" assertionFn).follow
    intro _
    apply (operand scope false a).follow
    intro v
    apply (operand scope false b).follow
    intro w
    exact equality v w
  | raises k strict op =>
    apply (globalAt scope "assert" assertionFn).follow
    intro _
    apply (globalAt scope k.name k.ctor).follow
    intro _
    exact catchAt k (executeOp scope strict op)

def stmts (scope : Scope) : (cs : List Statement) → Built (statements scope cs)
  | [] => result ()
  | c::cs => (stmt scope c).follow fun _ => stmts scope cs

def nested (b : Block) : Built (block b) :=
  (frames [] b.entries).follow fun scope => stmts scope b.body

end JsProof.Test262.ProxyWith.ScopeFlow
