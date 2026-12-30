import Test262DerivedReturnAgain
import ObjectFunctionDispatch
import Test262CallTargetInvoke

/-!
Bound and unbound return paths, and explicit Function.prototype.call on a class.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DerivedReturn
open JsProof.Objects
open GeneratorMeta (V key num)
open FunctionNew (Store deny)
open TargetSuper (Why fresh origin Build)
open TopLevel (varProperty)
open CallTarget (global root initial read)
open JsProof.Values (Number)
open GeneratorMeta (flag hidden fn)
open TargetSuper (build args Ran value)
open FunctionNew (noop)


def classFn (_ : Store) (i : ObjectId) : Bool := decide (i = 9 ∨ i = 11)

/-- Both class constructors are callable, but their [[Call]] operation rejects
entry, even with an explicit object as thisArgument. -/
def onlyClass : FunctionDispatch.Invoke Unit := fun h i _ _ =>
  if classFn h i then some (.typeError,h) else none

def Refused (h : Store) (fn self : ObjectId) :=
  FunctionDispatch.run classFn CallTarget.readArgs onlyClass h (.object self)
    (.call p12.args) (.object fn) = some (.typeError,h) ∧
  FunctionDispatch.Forwarded CallTarget.readArgs onlyClass h fn (.object self)
    (.call p12.args) (.typeError,h)

theorem refused {h fn self} (yes : classFn h fn = true) : Refused h fn self := by
  have ok : onlyClass h fn (.object self) p12.args = some (.typeError,h) := by
    unfold onlyClass
    rw [yes,ite_eq_left rfl]
  have run : FunctionDispatch.Forwarded CallTarget.readArgs onlyClass h fn (.object self)
      (.call p12.args) (.typeError,h) := .called rfl ok
  exact ⟨(FunctionDispatch.callable yes).mpr run,run⟩

def h10 := (h9.allocate born).2
def h11 := (h10.allocate born).2
def bad := fresh ⟨9,some 8⟩ "BadSubclass" 0 h11

def choose (s : TargetSuper.State) : V → TargetSuper.Reply ObjectId
  | .object i => (.ok i,s)
  | .primitive .undef => value s
  | _ => (.error .invalid,s)

theorem choose_object (s : TargetSuper.State) (i : ObjectId) :
    choose s (.object i) = (.ok i,s) := rfl

theorem choose_empty (s : TargetSuper.State) : choose s .undef = value s := rfl

theorem choose_unbound (h : Store) :
    choose ⟨h,none⟩ .undef = (.error .uninitialized,⟨h,none⟩) := rfl

def names : List TargetSuper.Binding :=
  [("Base",9),("Subclass",11),("Subclass2",17),("BadSubclass",27)]

def Calls (strict : Bool) :=
  choose ⟨h3,some 15⟩ (.object 15) = (.ok 15,⟨h3,some 15⟩) ∧
  choose ⟨h6,some 19⟩ .undef = (.ok 19,⟨h6,some 19⟩) ∧
  choose ⟨h8,some 23⟩ .undef = (.ok 23,⟨h8,some 23⟩) ∧
  Get deny h9 11 callKey (.object 11) 3 (.normal (.object 7),h9) ∧
  FunctionNew.Base.Constructed deny noop 0 2 h9.nodes.length h9 (.normal (.object 24),h10) ∧
  Refused h10 11 24 ∧
  Get deny h10 9 callKey (.object 9) 2 (.normal (.object 7),h10) ∧
  FunctionNew.Base.Constructed deny noop 0 2 h10.nodes.length h10 (.normal (.object 25),h11) ∧
  Refused h11 9 25 ∧
  TargetSuper.extendsFrom bad 27 26 ∧
  choose ⟨bad,none⟩ .undef = (.error .uninitialized,⟨bad,none⟩) ∧
  read bad b (.object 13) ∧ read bad s (.object 15) ∧
  read bad s2 (.object 19) ∧ read bad s3 (.object 23) ∧
  ∃ e, TargetSuper.lexically strict root4 names = some e ∧
    e.read (.script strict) (key "Base") = some (.object 9) ∧
    e.read (.script strict) (key "Subclass") = some (.object 11) ∧
    e.read (.script strict) (key "Subclass2") = some (.object 17) ∧
    e.read (.script strict) (key "BadSubclass") = some (.object 27) ∧
    e.target = root4

theorem calls (strict : Bool) : Calls strict :=
  ⟨rfl,rfl,rfl,get_iff.mpr rfl,FunctionNew.Base.construct_iff.mp rfl,refused rfl,
    get_iff.mpr rfl,FunctionNew.Base.construct_iff.mp rfl,refused rfl,TargetSuper.heritage rfl,
    choose_unbound _,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,
    _,rfl,rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.DerivedReturn
