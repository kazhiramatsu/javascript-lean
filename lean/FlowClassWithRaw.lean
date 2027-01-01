import FlowClassWithSignal

/-! Check the relevant lexical path before unqualified constants and
    identifiers. A literal empty object allocates in the live store. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.ProxyWith.ScopeFlow
open Objects
open GeneratorMeta (V Store key flag num)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Commands (receipt)

def raw (scope : Scope) : Atom → Code V
  | .value v => .read fun s => insist (s.constantClear scope v) (.done v)
  | .name x => .read fun s => insist (s.lexicalClear scope x) (fetch (s.global x) .done)
  | .empty => (fresh ProxyCall.dataObject).bind fun i => .done (.object i)
  | .unscopables => .read fun s => insist (s.lexicalClear scope "Symbol") (.done (.symbol 0))

theorem raw_effect (scope a s) : effect (raw scope a) s = s.raw scope a := by
  cases a with
  | value v =>
    rw [raw,effect,World.raw]
    cases s.constantClear scope v <;> rfl
  | name x =>
    rw [raw,effect,World.raw]
    cases s.lexicalClear scope x <;> cases s.global x <;> rfl
  | empty => rfl
  | unscopables =>
    rw [raw,effect,World.raw]
    cases s.lexicalClear scope "Symbol" <;> rfl

def expression (scope : Scope) (a : Atom) : Built (action fun s => s.raw scope a) :=
  computed (raw scope a) (raw_effect scope a)

def unwrap (v : V) : Built (object v) := by
  cases v with
  | object i => exact result i
  | _ => exact refuse

def integer (v : V) : Built (asInt v) := by
  cases v with
  | primitive d =>
    cases d with
    | number n => exact result n
    | _ => exact refuse
  | _ => exact refuse

def sum (v w : V) : Built (add v w) := by
  apply (integer v).follow
  intro a
  apply (integer w).follow
  intro b
  apply (requireSome (CallbackScripts.exactAdd a b)).follow
  intro c
  exact result (Objects.Value.primitive (.number c))

end JsProof.Test262.ProxyWith.ScopeFlow
