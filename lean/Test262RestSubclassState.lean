import Test262RestSubclassLoop

/-!
Install lexical class bindings and a distinct var binding. Initialize both arguments objects and both rest bindings. The derived frame retains its original actuals while super constructs with the explicit list and the derived newTarget.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RestSubclass
open JsProof.Objects
open GeneratorMeta (V key num unpack repack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken numberToken)
open ArrayScripts (arrayProto)
open Objects.Assign (lengthKey indexKey)
open RestArguments (object capture Captured global numbers number message same)
open FunctionNew (Store deny)
open TargetSuper (fresh origin extendsFrom constructor proto lexically)

def slot := key "c"
def blank := RestArguments.root.put slot (TopLevel.varProperty .undef)
def start : Store := ⟨RestArguments.initial.nodes,()⟩
def reserved := start.setNode global blank
def base := fresh origin "Base" 0 reserved
def child := fresh ⟨9,some 8⟩ "Child" 0 base
def names : List TargetSuper.Binding := [("Base",9),("Child",11)]
def baseKey := key "base"
def childKey := key "child"
def receiver := Objects.Value.object 14

def Layout (strict : Bool) :=
  GlobalVar.Introduced global strict start slot reserved ∧
  base.node 8 = some (proto (some 0) 9) ∧
  base.node 9 = some (constructor "Base" 0 1 8) ∧ extendsFrom base 9 8 ∧
  child.node 10 = some (proto (some 8) 11) ∧
  child.node 11 = some (constructor "Child" 0 9 10) ∧
  ∃ e, lexically strict blank names = some e ∧
    e.read (.script strict) (key "Base") = some (.object 9) ∧
    e.read (.script strict) (key "Child") = some (.object 11) ∧ e.target = blank

theorem layout (strict : Bool) : Layout strict :=
  ⟨GlobalVar.introduced rfl _,rfl,rfl,TargetSuper.heritage rfl,rfl,rfl,_,rfl,rfl,rfl,rfl⟩

def actuals (h : Store) (vs : List V) := (h.allocate (Arguments.visible 0 vs)).2
def prepare (h : Store) (vs : List V) :=
  ((actuals h vs).allocate (object vs)).2

def Initialized (h : Store) (id : ObjectId) (p : Triple) :=
  let a := actuals h p.values
  let ready := prepare h p.values
  let projected := RestArguments.packed (view a) p.values
  h.nodes.length = id ∧ h.node id = none ∧
  ready.node id = some (Arguments.visible 0 p.values) ∧
  Arguments.Apply.Listed deny ready id p.values ∧
  Captured (view a) 0 p.values p.values (id+1) projected ∧
  projected.nodes = ready.nodes ∧ ready.node (id+1) = some (object p.values)

theorem initialized (h : Store) (p : Triple) : Initialized h h.nodes.length p := by
  let o := Arguments.visible 0 p.values
  let a := actuals h p.values
  have made := Heap.allocate_preserves (h.node_allocate o) (object p.values)
  have size : a.nodes.length = h.nodes.length + 1 := by
    change (h.nodes ++ [o]).length = _
    rw [List.length_append];rfl
  have fresh := a.node_allocate (object p.values)
  change (prepare h p.values).node a.nodes.length = some (object p.values) at fresh
  rw [size] at fresh
  have small : p.values.length ≤ Arrays.maxLength := by change 3 ≤ Arrays.maxLength;decide
  have got := capture (view a) 0 p.values small
  change Captured (view a) 0 p.values p.values a.nodes.length _ at got
  rw [size] at got
  exact ⟨rfl,h.allocate_fresh o,made,Arguments.Apply.visible_list made small _,got,rfl,fresh⟩

def outer (p : Triple) := prepare child p.values
def allocated (p : Triple) :=
  ((outer p).allocate (FunctionNew.Base.fresh 0 (.object 10))).2
def inner (p q : Triple) := prepare (allocated p) q.values
def parentInstance := (FunctionNew.Base.fresh 0 (.object 10)).put baseKey (.fresh (.object 16))
def stored (p q : Triple) := (inner p q).setNode 14 parentInstance
def afterBase (p q : Triple) := copy (stored p q) q
def childInstance := parentInstance.put childKey (.fresh (.object 13))
def afterChild (p q : Triple) := (afterBase p q).setNode 14 childInstance
def built (p q : Triple) := copy (afterChild p q) p
def result (p q : Triple) :=
  (built p q).setNode global (blank.put slot (TopLevel.varProperty receiver))

def baseBody (_f _n : ObjectId) (xs : List V) : FunctionNew.Base.Body Unit :=
  fun self h => do
    let s := prepare h xs
    let (.normal true,t) ← Objects.set deny s self baseKey (.object (h.nodes.length+1))
      (.object self) 4 | none
    pure (.normal .undef,(t.allocate (object xs)).2)

def invoke := TargetSuper.build baseBody

def Entered (p q : Triple) :=
  Initialized child 12 p ∧
  (CallTarget.enter 11 11 p.values none).receiver = none ∧
  TargetSuper.Ran 11 9 (TargetSuper.args q.values) invoke 11 ⟨outer p,none⟩
    (.normal 14,⟨afterBase p q,some 14⟩) ∧
  FunctionNew.Base.Constructed deny (baseBody 9 11 q.values) 0 11 (outer p).nodes.length
    (outer p) (.normal receiver,afterBase p q) ∧
  (allocated p).node 14 = some (FunctionNew.Base.fresh 0 (.object 10)) ∧
  Initialized (allocated p) 15 q ∧
  (CallTarget.enter 9 11 q.values (some 14)).value = .object 11 ∧
  (CallTarget.enter 11 11 p.values (some 14)).receiver = some receiver

theorem entered (p q : Triple) : Entered p q :=
  ⟨initialized _ _,rfl,TargetSuper.super_enter rfl rfl rfl rfl,
    FunctionNew.Base.construct_iff.mp rfl,rfl,initialized _ _,rfl,rfl⟩

end JsProof.Test262.RestSubclass
