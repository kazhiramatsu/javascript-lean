import Test262SmStrictBindingsRead

/-!
The fresh lexical never mutates the global object. A function-expression name cell has writable=false and its binding is non-strict. Failure of assign alone never proves a TypeError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictBindings
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)


open Objects.TopLevel (Env Goal Cell)
open Negative.Bindings (Parameter boundNames)


def base : Env := ⟨{},[]⟩

def setup (outer : Env) (k : Key) (value : V) (writable : Bool) :=
  (outer.push k ⟨none,writable⟩).push k ⟨some value,writable⟩

theorem initialized (outer k v w) :
    (outer.push k ⟨none,w⟩).initialize k v = some (setup outer k v w) :=
  TopLevel.initialize_head ..

def mutable (m : Bool) (outer : Env) (k : Key) (rhs : V) : Option (V × Env) := do
  let scope ← outer.declare (.script m) k .mutable
  let init ← scope.initialize k .undef
  let done ← init.assign (.script m) k rhs
  pure (rhs,done)

structure Local (m : Bool) (outer : Env) (k : Key) (rhs : V) (done : Env) : Prop where
  run : mutable m outer k rhs = some (rhs,done)
  before : (outer.push k ⟨none,true⟩).read (.script m) k = none
  ready : (setup outer k .undef true).read (.script m) k = some .undef
  read : done.read (.script m) k = some rhs
  global : done.target = outer.target
  other : ∀ q, k ≠ q → done.read (.script m) q = outer.read (.script m) q

theorem allowed (m : Bool) {outer : Env} {k : Key} (rhs : V)
    (free : TopLevel.find k outer.locals = none) :
    ∃ done, Local m outer k rhs done := by
  let ready := setup outer k .undef true
  have start : outer.declare (.script m) k .mutable = some (outer.push k ⟨none,true⟩) := by
    unfold Env.declare
    rw [free];rfl
  refine ⟨ready.push k ⟨some rhs,true⟩,?_,TopLevel.read_head ..,TopLevel.read_head ..,
    TopLevel.read_head ..,rfl,?_⟩
  · unfold mutable
    exact repack start (repack (initialized ..) (repack (TopLevel.assign_head ..) rfl))
  · intro q ne
    exact (TopLevel.read_other _ _ ne _).trans
      ((TopLevel.read_other _ _ ne _).trans (TopLevel.read_other _ _ ne _))

-- The name created by InstantiateOrdinaryFunctionExpression has [[Strict]]
-- false. Failure of an unrelated write or missing cell never enters this rule.
def immutableName (m : Bool) (scope : Env) (k : Key) (rhs : V) :
    Option (Objects.Completion V × Env) := do
  let some ⟨some _,false⟩ := TopLevel.find k scope.locals | none
  if m then pure (.typeError,scope) else pure (.normal rhs,scope)

structure Shadow (m : Bool) (outer : Env) (k : Key) (fn rhs : V)
    (c : Objects.Completion V) : Prop where
  fresh : (outer.push k ⟨none,false⟩).initialize k fn = some (setup outer k fn false)
  visible : (setup outer k fn false).read (.script m) k = some fn
  denied : (setup outer k fn false).assign (.script m) k rhs = none
  body : immutableName m (setup outer k fn false) k rhs = some (c,setup outer k fn false)
  outcome : c = if m then .typeError else .normal rhs
  escaped : (setup outer k fn false).target = outer.target

theorem immutable (m outer k fn rhs) :
    Shadow m outer k fn rhs (if m then .typeError else .normal rhs) := by
  refine ⟨initialized ..,TopLevel.read_head ..,TopLevel.immutable ..,?_,rfl,rfl⟩
  simp only [immutableName,setup,Env.push,TopLevel.find_head]
  cases m <;> rfl

end JsProof.Test262.SmStrictBindings
