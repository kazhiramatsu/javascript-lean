import Test262TargetSuperClass

/-!
Child delegates to Parent, whose pre-super assignment reads its newTarget while this is still unbound. Base receives the same selected constructor, allocates with Child.prototype and performs its own later write. Both derived slots bind to that fresh receiver.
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

namespace Constructor

def b := key "baseNewTarget"
def p := key "parentNewTarget"
def one := CallTarget.root.put b (varProperty .undef)
def vars := one.put p (varProperty .undef)
def declared := initial.setNode global vars
def base := fresh origin "Base" 0 declared
def par := fresh ⟨7,some 6⟩ "Parent" 0 base
def child := fresh ⟨9,some 8⟩ "Child" 0 par
def names : List Binding := [("Base",7),("Parent",9),("Child",11)]
def target := Objects.Value.object 11
def logged := vars.put p (varProperty target)
def before := child.setNode global logged
def born := (before.allocate (FunctionNew.Base.fresh 0 (.object 10))).2
def after := born.setNode global (logged.put b (varProperty target))

def Layout (strict : Bool) :=
  GlobalVar.Introduced global strict initial b (initial.setNode global one) ∧
  GlobalVar.Introduced global strict (initial.setNode global one) p declared ∧
  extendsFrom base 7 6 ∧ extendsFrom par 9 8 ∧
  child.node 11 = some (constructor "Child" 0 9 10) ∧
  child.node 10 = some (proto (some 8) 11) ∧
  ∃ e, lexically strict vars names = some e ∧
    e.read (.script strict) (key "Base") = some (.object 7) ∧
    e.read (.script strict) (key "Parent") = some (.object 9) ∧
    e.read (.script strict) (key "Child") = some target ∧
    e.target = vars ∧ vars.own (key "Child") = none

theorem layout (strict : Bool) : Layout strict :=
  ⟨GlobalVar.introduced rfl _,GlobalVar.introduced rfl _,
    heritage rfl,heritage rfl,rfl,rfl,_,rfl,rfl,rfl,rfl,rfl,rfl⟩

def baseBuild := build (baseBody b)
def runParent : Build := fun h f vs n => do
  let val ← CallTarget.getNewTarget [some (enter f n vs none)]
  let t ← GlobalVar.write global h p .undef val
  explicit 9 7 baseBuild [] t f vs n

def Record :=
  let e := enter 9 11 [] none
  let bFrame := enter 7 11 [] (some 12)
  CallTarget.getNewTarget [some e] = some target ∧ e.receiver = none ∧
  GlobalVar.Assigned global deny true child p .undef e.value before ∧
  Get deny before 11 (key "prototype") target 12 (.normal (.object 10),before) ∧
  before.node 12 = none ∧ born.node 12 = some (FunctionNew.Base.fresh 0 (.object 10)) ∧
  FunctionNew.Base.Constructed deny (baseBody b 7 11 []) 0 11 12 before
    (.normal (.object 12),after) ∧
  CallTarget.getNewTarget [some bFrame,some e] = some target ∧
  GlobalVar.Assigned global deny true born b .undef bFrame.value after

theorem record : Record :=
  ⟨rfl,rfl,GlobalVar.assigned _ rfl _,get_iff.mpr rfl,rfl,rfl,
   FunctionNew.Base.construct_iff.mp rfl,rfl,GlobalVar.assigned _ rfl _⟩

def ChildStep := Ran 11 9 (args []) runParent 11 ⟨child,none⟩ (.normal 12,⟨after,some 12⟩)
def ParentStep := Ran 9 7 (args []) baseBuild 11 ⟨before,none⟩ (.normal 12,⟨after,some 12⟩)

def Complete (strict : Bool) :=
  Layout strict ∧ Record ∧ ChildStep ∧ ParentStep ∧
  after.node 12 = some (FunctionNew.Base.fresh 0 (.object 10)) ∧
  read after p target ∧ read after b target

theorem complete (strict : Bool) : Complete strict := by
  have step : ParentStep := SuperCall.run_iff.mp rfl
  have sent := explicit_done step []
  have ran : runParent child 9 [] 11 = some (12,after) := sent
  have first : ChildStep := .normal rfl rfl rfl (by
    change invoke runParent ⟨child,none⟩ 9 [] 11 = _
    unfold invoke
    rw [show (⟨child,none⟩ : State).heap = child from rfl,ran]) rfl rfl
  exact ⟨layout strict,record,first,step,rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩

end Constructor

end JsProof.Test262.TargetSuper
