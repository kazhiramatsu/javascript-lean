import Test262ClassEntryStrict

/-!
An ordinary function's writable prototype is replaced with an object literal carrying a setter. DefineMethodProperty bypasses it and installs an own method on the derived prototype. An ordinary assignment to the same key would instead throw.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassEntry
open JsProof.Objects
open JsProof.Values (Datum)
open GeneratorMeta (V key num fn str ascii hidden)
open FunctionNew (Store deny)
open TargetSuper (fresh origin proto constructor)
open TopLevel (varProperty)
open CallTarget (global root initial read)

namespace Define

def baseName := key "B"
def prop := key "prototype"
def method := key "m"
def rootError := root.put (key "Error") (.data (.object 7) true false true)
def init :=
  let t := initial.setNode global rootError
  ((t.allocate Strict.errorProto).2.allocate Strict.errorCtor).2
def declaration := (FunctionNew.ordinary init "B" 0).2
def boundRoot := rootError.put baseName (varProperty (.object 9))
def bound := declaration.setNode global boundRoot
def setter := fn 1 "set m" 1

def literal : Object :=
  {prototype := some 0,properties := [
    (key "constructor",.fresh (.object 9)),(method,.accessor none (some 10) true true)]}
def pair := ((bound.allocate setter).2.allocate literal).2
def rewritten := (FunctionNew.ordinaryFunction "B" 0 8).put prop (.data (.object 11) true false false)
def base := pair.setNode 9 rewritten
def ready := fresh ⟨9,some 11⟩ "C" 0 base
def prepared := (ready.allocate (fn 1 "m" 0)).2
def baseProto := proto (some 11) 13
def defined := baseProto.put method (.data (.object 14) true false true)
def child := prepared.setNode 12 defined
def self := Objects.Value.object 15
def object := FunctionNew.Base.fresh 0 (.object 12)
def done := (child.allocate object).2
def entry := CallTarget.call global true 14 (.explicit 15) []

def invoke (value : V) (h : Store) : Option (Outcome Unit V) := do
  let (.normal (.object i),t) ← Objects.get deny h 15 method self 2 | none
  guard (i = 14)
  pure (.normal value,t)

def assign : Calls Unit := fun k receiver args h =>
  if k = 10 ∧ receiver = Objects.Value.object 12 ∧ args = [Objects.Value.object 14] then
    let (id,t) := h.allocate {prototype := some 6}
    (.throwValue (.object id),t)
  else (.throwValue .undef,h)

def raised := (prepared.allocate {prototype := some 6}).2

/-- Writing instead of defining a method would enter the inherited
setter with the new method as the argument. -/
theorem assignment_differs :
    Set assign prepared 12 method (.object 14) (.object 12) 2 (.throwValue self,raised) ∧
    raised.node 12 = some baseProto ∧
    raised.node 15 = some {prototype := some 6} ∧
    Get deny raised 15 (key "constructor") self 2 (.normal (.object 7),raised) ∧
    raised.node 12 ≠ child.node 12 := by
  refine ⟨set_iff.mpr rfl,rfl,rfl,get_iff.mpr rfl,?_⟩
  change some baseProto ≠ some defined
  decide

theorem result (v : V) : invoke v done = some (.normal v,done) := rfl

def Observed (strict : Bool) :=
  GlobalVar.FunctionBound global deny declaration baseName 9 bound ∧
  read bound baseName (.object 9) ∧
  pair.node 10 = some setter ∧ pair.node 11 = some literal ∧
  Set deny pair 9 prop (.object 11) (.object 9) 1 (.normal true,base) ∧
  TargetSuper.extendsFrom base 9 11 ∧
  ready.node 13 = some (constructor "C" 0 9 12) ∧
  prepared.node 12 = some baseProto ∧
  prepared.node 14 = some (fn 1 "m" 0) ∧
  Properties.Applied baseProto method {value := some (.object 14), writable := some true, enumerable := some false, configurable := some true} defined ∧
  child.node 12 = some defined ∧ child.node 11 = some literal ∧ child.node 15 = none ∧
  (∃ e, TargetSuper.lexically strict boundRoot [("C",13)] = some e ∧
    e.read (.script strict) (key "C") = some (.object 13)) ∧
  TargetSuper.parent 13 ⟨child,none⟩ = (.ok 9,⟨child,none⟩) ∧
  FunctionNew.Base.Constructed deny FunctionNew.noop 0 13 child.nodes.length child
    (.normal self,done) ∧
  done.node 15 = some object ∧
  Get assign done 15 method self 2 (.normal (.object 14),done) ∧
  entry.receiver = some self ∧ entry.callee = 14 ∧ entry.args = []

theorem observed (strict : Bool) : Observed strict :=
  ⟨GlobalVar.functionBound _ rfl,get_iff.mpr rfl,rfl,rfl,set_iff.mpr rfl,
    TargetSuper.heritage rfl,rfl,rfl,rfl,Properties.define_iff.mp rfl,rfl,rfl,rfl,
    ⟨_,rfl,rfl⟩,rfl,FunctionNew.Base.construct_iff.mp rfl,rfl,get_iff.mpr rfl,rfl,rfl,rfl⟩

end Define

end JsProof.Test262.ClassEntry
