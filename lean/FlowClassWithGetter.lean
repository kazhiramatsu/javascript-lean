import FlowClassWithGetterOps

/-! Resolve the descriptor and accessor independently. The getter event
    and its captured effects precede either completion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.ProxyWith.ScopeFlow
open Objects
open GeneratorMeta (V Store key flag num)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Commands (receipt)

def count (scope : Scope) (x : String) : Built (alter fun s => s.bump scope x) :=
  changed (bump scope x) (bump_effect scope x)

def runGetter (owner : ObjectId) (k : Key) (c : Closure) : Built (getter owner k c) := by
  apply (record (.getter owner k)).follow
  intro _
  obtain ⟨scope,code⟩ := c
  cases code with
  | raises =>
    apply read.follow
    intro s
    apply (require (s.lexicalClear scope "Test262Error")).follow
    intro _
    exact fault .getter
  | count x =>
    apply (count scope x).follow
    intro _
    exact result Objects.Value.undef
  | remove x base field =>
    apply (count scope x).follow
    intro _
    apply (changed (f := fun s => s.remove scope base field)
      (remove scope base field) (remove_effect scope base field)).follow
    intro _
    exact result (Objects.Value.primitive .null)
  | flip x field toggle =>
    apply (count scope x).follow
    intro _
    exact computed (flip scope field toggle) (flip_effect scope field toggle)

def lookupProperty (owner : ObjectId) (k : Key) : Built (readProperty owner k) := by
  apply (inspectAt fun s => property s owner k).follow
  intro d
  cases d with
  | none => exact result Objects.Value.undef
  | some a =>
    cases a with
    | data v => exact result v
    | accessor get =>
      cases get with
      | none => exact result Objects.Value.undef
      | some id =>
        apply (inspectAt fun s => find id s.getters).follow
        intro c
        exact runGetter owner k c

end JsProof.Test262.ProxyWith.ScopeFlow
