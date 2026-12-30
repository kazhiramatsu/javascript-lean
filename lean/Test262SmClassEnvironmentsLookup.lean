import Test262SmClassEnvironmentsEarly

/-!
Distinct lexical classes allocate distinct constructor and prototype pairs. The inner class name shadows an identically named outer class. A method parameter is still closer. The comparison evaluates strict equality on object identities and rejects unmodeled free values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassEnvironments
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

open SmSuperDispatch (number)

abbrev Bindings := List (String × V)

def scope (inside outside : String) : Bindings :=
  [(inside,.object 7),(outside,.object 5)]

def classes (x y : String) :=
  SmSuperSpread.install (SmSuperSpread.install FunctionNew.start x 0) y 0

structure PairReady (x y : String) : Prop where
  outer : (classes x y).node 5 = some (TargetSuper.constructor x 0 1 4)
  inner : (classes x y).node 7 = some (TargetSuper.constructor y 0 1 6)
  own : Defaults.lookup y (scope y x) = some (.object 7)
  ancestor : x ≠ y → Defaults.lookup x (scope y x) = some (.object 5)

theorem pairReady (x y : String) : PairReady x y :=
  ⟨rfl,rfl,by rw [scope,Defaults.lookup,ite_eq_left rfl],fun ne => by
    rw [scope,Defaults.lookup,ite_eq_right ne,Defaults.lookup,ite_eq_left rfl]⟩

def comparison (n : Nested) : Option Bool := do
  let (.object l) ← Defaults.lookup n.left (scope n.inner n.outer) | none
  let (.object r) ← Defaults.lookup n.right (scope n.inner n.outer) | none
  pure (decide (l = r))

structure Compared (n : Nested) : Prop where
  layout : PairReady n.outer n.inner
  outer : Dispatch n.outer .test
  inner : Dispatch n.inner .test
  read : ∃ i j, Defaults.lookup n.left (scope n.inner n.outer) = some (.object i) ∧
      Defaults.lookup n.right (scope n.inner n.outer) = some (.object j) ∧ decide (i = j) = n.expected

theorem compared_iff {n} : comparison n = some n.expected ↔ Compared n := by
  constructor
  · intro done
    refine ⟨pairReady ..,dispatched ..,dispatched ..,?_⟩
    obtain ⟨left,l,done⟩ := unpack done
    cases left with
    | primitive | symbol => cases done
    | object i =>
      obtain ⟨right,r,done⟩ := unpack done
      cases right with
      | primitive | symbol => cases done
      | object j => exact ⟨i,j,l,r,Option.some.inj done⟩
  · intro done
    obtain ⟨i,j,l,r,v⟩ := done.read
    exact repack l (repack r (congrArg some v))

theorem twoBindings (x y : String) (different : x ≠ y) :
    Compared ⟨x,y,x,y,false⟩ ∧ Compared ⟨x,x,x,x,true⟩ :=
  ⟨⟨pairReady ..,dispatched ..,dispatched ..,
      ⟨5,7,(pairReady x y).ancestor different,(pairReady x y).own,rfl⟩⟩,
    ⟨pairReady ..,dispatched ..,dispatched ..,⟨7,7,(pairReady x x).own,(pairReady x x).own,rfl⟩⟩⟩

def parameterScope (p : Parameter) : Bindings := [(p.formal,num p.value),(p.name,.object 5)]

def Argument (p : Parameter) :=
  Dispatch p.name .parameter ∧ Defaults.lookup p.body (parameterScope p) = some (num p.expected)

theorem argument_iff {p : Parameter} :
    Defaults.lookup p.body (parameterScope p) = some (num p.expected) ↔ Argument p :=
  ⟨fun found => ⟨dispatched ..,found⟩,And.right⟩

theorem shadows (x : String) (n : Nat) : Argument ⟨x,x,x,n,n⟩ := by
  refine ⟨dispatched ..,?_⟩
  change Defaults.lookup x [(x,num n),(x,Value.object 5)] = some (num n)
  rw [Defaults.lookup,ite_eq_left rfl]

end JsProof.Test262.SmClassEnvironments
