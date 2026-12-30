import Test262TargetSuperClass

/-!
A super property reference starts at Parent.prototype and passes the initialized Child receiver to the getter. The getter call has its own undefined newTarget while the outer constructor keeps Child.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TargetSuper
open JsProof.Objects
open GeneratorMeta (V key num unpack repack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken)
open FunctionNew (ordinary deny)
open TopLevel (varProperty)
open AsyncActivation (Receiver bindThis)
open FunctionDispatch (Request)
open CallTarget (slot global read save call null initial Store enter)

namespace Accessor

def attr := key "attr"
def declared (v : V) := initial.setNode global (CallTarget.newSlot v)
def shell := fresh origin "Parent" 0 (declared null)
def method := GeneratorMeta.fn 1 "get attr" 0
def literal := (shell.allocate method).2
def full := (proto (some 0) 7).put attr (.accessor (some 8) none false true)
def par := literal.setNode 6 full
def child := fresh ⟨7,some 6⟩ "Child" 0 par
def names : List Binding := [("Parent",7),("Child",10)]
def target := Objects.Value.object 10
def receiver := Objects.Value.object 11
def built := (child.allocate (FunctionNew.Base.fresh 0 (.object 9))).2
def done := built.setNode global (CallTarget.newSlot .undef)

def Layout (strict : Bool) :=
  GlobalVar.Introduced global strict initial slot (declared .undef) ∧
  GlobalVar.Placed global deny strict (declared .undef) slot null (declared null) ∧
  shell.node 6 = some (proto (some 0) 7) ∧
  Properties.Applied (proto (some 0) 7) attr
    {getter := some (some 8),enumerable := some false,configurable := some true} full ∧
  par.node 8 = some method ∧ extendsFrom par 7 6 ∧
  child.node 10 = some (constructor "Child" 0 7 9) ∧ child.node 9 = some (proto (some 6) 10) ∧
  ∃ e, lexically strict (CallTarget.newSlot null) names = some e ∧
    e.read (.script strict) (key "Parent") = some (.object 7) ∧
    e.read (.script strict) (key "Child") = some target ∧
    e.target = CallTarget.newSlot null

theorem layout (strict : Bool) : Layout strict :=
  ⟨GlobalVar.introduced rfl _,GlobalVar.placed _ rfl _,rfl,
   Properties.define_iff.mp rfl,rfl,heritage rfl,rfl,rfl,_,rfl,rfl,rfl,rfl⟩

def base := build noBody
def ctor := enter 10 10 [] (some 11)
def getter := call global true 8 (.explicit 11) []

def hooks : Compound.Property.Hooks Unit where
  realm := ⟨0,fun _ => none,fun s _ _ => s⟩
  calls := CallTarget.getters true
  toKey := fun _ _ => none

def pending : SuperRef.Pending := ⟨.object 6,GeneratorMeta.str "attr",receiver⟩
def location : SuperRef.Location := ⟨.object 6,attr,receiver⟩
def constant (v : V) : Compound.Property.Expression Unit := fun h => some (.normal v,h)

def Selected :=
  Ran 10 7 (args []) base 10 ⟨child,none⟩ (.normal 11,⟨built,some 11⟩) ∧
  FunctionNew.Base.Constructed deny FunctionNew.noop 0 10 11 child (.normal receiver,built) ∧
  built.node 11 = some (FunctionNew.Base.fresh 0 (.object 9)) ∧
  ctor.receiver = some receiver ∧ CallTarget.getNewTarget [some ctor] = some target ∧
  SuperRef.resolve 9 (constant receiver) (constant (GeneratorMeta.str "attr")) built =
    some (.normal pending,built) ∧
  SuperRef.Read hooks built pending (.normal (location,.undef),done) ∧
  Get hooks.calls built 6 attr receiver 12 (.normal .undef,done) ∧
  getter.receiver = some receiver ∧
  CallTarget.getNewTarget [some getter,some ctor] = some .undef ∧
  CallTarget.Recorded true null getter built done ∧
  read done slot .undef

theorem selected : Selected :=
  ⟨SuperCall.run_iff.mp rfl,FunctionNew.Base.construct_iff.mp rfl,rfl,rfl,rfl,rfl,
   SuperRef.read_iff.mp rfl,get_iff.mpr rfl,rfl,rfl,CallTarget.recorded _ rfl,get_iff.mpr rfl⟩

end Accessor

end JsProof.Test262.TargetSuper
