import Test262AsyncSelfCatch

/-!
No host flag. Show both the own-property check and absence up the prototype chain. The unreachable callback is quantified over all actions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncSelf
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (equal same_iff returns exact_test)
open ResourceStack (gate)

def finish : Option (TryFlow.Outcome World V) → Option World
  | some (.normal (some .undef),u) => some u
  | _ => none

theorem finished {r t} (ok : finish r = some t) : r = some (.normal (some .undef),t) := by
  cases r <;> try cases ok; done
  rename_i x
  obtain ⟨r,u⟩ := x
  cases r <;> try cases ok; done
  rename_i v
  cases v <;> try cases ok; done
  rename_i d
  cases d <;> try cases ok; done
  rename_i primitive
  cases primitive <;> cases ok
  rfl

theorem admitted {strict action h t}
    (ok : enabled strict action h = some (.normal (some .undef),t)) :
    fetch strict "$DONE" h = some (.object 37) ∧ action h = some (.normal (some .undef),t) := by
  obtain ⟨x,read,rest⟩ := Assign.bind_some_iff.mp ok
  cases x with
  | none =>
    obtain ⟨_,_,last⟩ := (Assign.bind_some_iff
      (x := HarnessSelf.make h (.object 2) [TryCatch.field "message" (.primitive (.text missingFlag))])).mp rest
    cases last
  | some =>
    obtain ⟨_,yes,last⟩ := Assign.bind_some_iff.mp rest
    exact ⟨gate.mp yes,last⟩

def poisoned (strict : Bool) (msg : Text) : Action := fun h => do
  let (e,t) ← makeError strict "Error" (some msg) h
  pure (.thrown e,t)

def without (strict : Bool) (msg : Text) : Option World := do
  let (i,t) := initial.allocate HarnessSelf.functionObject
  let s ← HarnessSelf.declare strict "makePromise" (.object i) t
  guard (fetch strict "globalThis" s = some (.object 1))
  let o ← s.node 1
  guard (o.own (key "$DONE") = none)
  let .none ← absent s | none
  guard (fetch strict "makePromise" s = some (.object i))
  let expected ← fetch strict "Test262Error" s
  let (.returned .undef,u) ← TryFlow.run .undef (enabled strict (poisoned strict msg))
    (some (TryCatch.catchAs "thrown" (HarnessSelf.catches strict expected []))) none s | none
  pure u

def Without (strict : Bool) (msg : Text) (u : World) : Prop :=
  ∃ i t s o expected, initial.allocate HarnessSelf.functionObject = (i,t) ∧
    HarnessSelf.declare strict "makePromise" (.object i) t = some s ∧
    fetch strict "globalThis" s = some (.object 1) ∧ s.node 1 = some o ∧
    o.own (key "$DONE") = none ∧ Search s 1 (key "$DONE") s.nodes.length none ∧
    fetch strict "makePromise" s = some (.object i) ∧ fetch strict "Test262Error" s = some expected ∧
    (∀ tail, enabled strict tail s = HarnessSelf.failWith missingFlag s) ∧
    TryFlow.Execution .undef (enabled strict (poisoned strict msg))
      (some (TryCatch.catchAs "thrown" (HarnessSelf.catches strict expected []))) none s
      (.returned .undef,u)

theorem disabled {strict msg u} (ok : without strict msg = some u) : Without strict msg u := by
  rw [without] at ok
  obtain ⟨s,decl,rest⟩ := (Assign.bind_some_iff (x := HarnessSelf.declare strict "makePromise"
    (.object (initial.allocate HarnessSelf.functionObject).1)
    (initial.allocate HarnessSelf.functionObject).2)).mp ok
  obtain ⟨_,global,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,own,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨x,chain,rest⟩ := Assign.bind_some_iff.mp rest
  cases x <;> try cases rest; done
  obtain ⟨_,fn,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨expected,ctor,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨r,t⟩,call,last⟩ := Assign.bind_some_iff.mp rest
  cases r <;> try cases last; done
  rename_i v
  cases v <;> try cases last; done
  rename_i d
  cases d <;> cases last
  exact ⟨_,_,s,o,expected,rfl,decl,gate.mp global,node,gate.mp own,search_iff.mpr chain,
    gate.mp fn,ctor,fun _ => not_entered _ _ _ chain,TryFlow.run_iff.mp call⟩

end JsProof.Test262.AsyncSelf
