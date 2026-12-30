import Test262AsyncClassSuperLayout

/-!
The inherited method is looked up relative to B.prototype. The actual receiver remains the initialized child even when the super call appears in the parameter environment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncClassSuper
open JsProof.Objects
open GeneratorMeta (V key num hidden fn)
open FunctionNew (Store deny)
open TargetSuper (fresh origin proto constructor)
open TopLevel (varProperty)
open CallTarget (global root initial read)
open JsProof.Values (Text)

def base := parent "child" "A"
def declared := fresh ⟨11,some 10⟩ "B" 0 base
def childProto := (proto (some 10) 14).put method (entry 15)
def child := (declared.allocate routine).2.setNode 13 childProto
def self := Objects.Value.object 16
def created := (child.allocate (ordinary 13)).2
def slot := key "child"
def assigned := created.setNode global ((reserved "child").put slot (varProperty self))
def outer := (assigned.allocate promise).2
def inner := (outer.allocate promise).2
def chained := (inner.allocate promise).2
def childFrame := frame 15 16
def parentFrame := frame 12 16

def Linked (strict : Bool) :=
  first strict "child" "A" ∧
  declared.node 13 = some (proto (some 10) 14) ∧
  declared.node 14 = some (constructor "B" 0 11 13) ∧
  Properties.Applied (proto (some 10) 14) method
    {value := some (.object 15),writable := some true,enumerable := some false,
      configurable := some true} childProto ∧
  child.node 15 = some routine ∧ TargetSuper.extendsFrom child 14 13 ∧
  (∃ e, TargetSuper.lexically strict (reserved "child") [("A",11),("B",14)] = some e ∧
    e.read (.script strict) (key "A") = some (.object 11) ∧
    e.read (.script strict) (key "B") = some (.object 14)) ∧
  (TargetSuper.parent 14 ⟨child,none⟩) = (.ok 11,⟨child,none⟩) ∧
  FunctionNew.Base.Constructed deny FunctionNew.noop 0 14 child.nodes.length child
    (.normal self,created) ∧
  created.node 16 = some (ordinary 13) ∧
  GlobalVar.Placed global deny strict created slot self assigned ∧
  read assigned slot self ∧
  Get deny assigned 16 method self 2 (.normal (.object 15),assigned) ∧
  childFrame.receiver = some self ∧ childFrame.args = []

theorem linked (strict : Bool) : Linked strict :=
  ⟨(first_done strict).1,rfl,rfl,Properties.define_iff.mp rfl,rfl,TargetSuper.heritage rfl,
    ⟨_,rfl,rfl,rfl⟩,rfl,FunctionNew.Base.construct_iff.mp rfl,rfl,GlobalVar.placed _ rfl _,
    get_iff.mpr rfl,get_iff.mpr rfl,rfl,rfl⟩

def hooks : Compound.Property.Hooks Unit where
  realm := ⟨0,fun _ => none,fun h _ _ => h⟩
  calls := deny
  toKey := fun _ _ => none

def constant (v : V) : Compound.Property.Expression Unit := fun h => some (.normal v,h)
def pending : SuperRef.Pending := ⟨.object 10,GeneratorMeta.str "method",self⟩
def location : SuperRef.Location := ⟨.object 10,method,self⟩

def invoke (h : Store) (fn receiver : V) : Option (Outcome Unit V) := do
  guard (fn = .object 12 ∧ receiver = self)
  let (i,t) := h.allocate promise
  pure (.normal (.object i),t)

theorem call_iff {h fn v out} :
    invoke h fn v = some out ↔ fn = .object 12 ∧ v = self ∧
      out = (.normal (.object h.nodes.length),(h.allocate promise).2) := by
  unfold invoke
  constructor
  · intro ok
    obtain ⟨_,g,ok⟩ := Assign.bind_some_iff.mp ok
    have yes : fn = .object 12 ∧ v = self := by
      by_cases ok : fn = .object 12 ∧ v = self
      · exact ok
      · simp only [guard,ok] at g
        cases g
    cases ok
    exact ⟨yes.1,yes.2,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

def Selected :=
  outer.node 13 = some childProto ∧
  SuperRef.resolve 13 (constant self) (constant pending.name) outer =
    some (.normal pending,outer) ∧
  SuperRef.Read hooks outer pending (.normal (location,.object 12),outer) ∧
  Get deny outer 10 method self outer.nodes.length (.normal (.object 12),outer) ∧
  location.base ≠ location.receiver ∧ location.receiver = self ∧
  SuperRef.call hooks 13 (constant self) (constant pending.name) invoke outer =
    some (.normal (.object 18),inner) ∧
  parentFrame.receiver = childFrame.receiver ∧ parentFrame.args = [] ∧
  CallTarget.getNewTarget [some parentFrame,some childFrame] = some .undef ∧
  Get deny inner 18 (key "constructor") (.object 18) 2 (.normal (.object 8),inner) ∧
  Get deny inner 17 (key "then") (.object 17) 2 (.normal (.object 9),inner) ∧
  chained.node 17 = some promise ∧ chained.node 18 = some promise ∧
  chained.node 19 = some promise ∧ chained.nodes.length = 20

theorem selected : Selected :=
  ⟨rfl,rfl,SuperRef.read_iff.mp rfl,get_iff.mpr rfl,by decide,rfl,rfl,rfl,rfl,rfl,
    get_iff.mpr rfl,get_iff.mpr rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.AsyncClassSuper
