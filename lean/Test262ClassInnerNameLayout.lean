import Test262ClassInnerNameEnv

/-!
Installing the setter preserves the getter descriptor. Each call checks its receiver, argument list, captured constructor and destination. A failed precondition in a total accessor hook is represented by a distinct sentinel that cannot discharge any proof goal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassInnerName
open JsProof.Objects
open JsProof.Values (Datum)
open GeneratorMeta (V key num fn)
open FunctionNew (Store deny)
open TargetSuper (fresh origin proto constructor)
open TopLevel (varProperty)
open CallTarget (global root initial read)

def m := key "m"
def x := key "x"
def freshObject := FunctionNew.Base.fresh 0 (.object 6)
def baseProto := proto (some 0) 7
def withM := baseProto.put m (.data (.object 8) true false true)
def withGet := withM.put x (.accessor (some 9) none false true)
def full := withGet.put x (.accessor (some 9) (some 10) false true)
def backed (o : Object) := initial.setNode global o
def shell (o : Object) := fresh origin "C" 0 (backed o)
def body (o : Object) :=
  let h := ((shell o).allocate (fn 1 "m" 0)).2
  let h := (h.allocate (fn 1 "get x" 0)).2
  let h := (h.allocate (fn 1 "set x" 1)).2
  h.setNode 6 full
def globals : Form → Object
  | .declaration => clear
  | .expression => cv
def start : Form → Store
  | .declaration => body clear
  | .expression => (body cv).setNode global expression

def Created (f : Form) :=
  let h := start f
  (shell (globals f)).node 6 = some baseProto ∧
  Properties.Applied baseProto m {value := some (.object 8), writable := some true, enumerable := some false, configurable := some true} withM ∧
  Properties.Applied withM x {getter := some (some 9), enumerable := some false, configurable := some true} withGet ∧
  Properties.Applied withGet x {setter := some (some 10), enumerable := some false, configurable := some true} full ∧
  h.node 6 = some full ∧ h.node 7 = some (constructor "C" 0 1 6) ∧
  h.node 8 = some (fn 1 "m" 0) ∧ h.node 9 = some (fn 1 "get x" 0) ∧
  h.node 10 = some (fn 1 "set x" 1) ∧ TargetSuper.extendsFrom h 7 6 ∧
  h.nodes.length = 11

theorem created (f : Form) : Created f := by
  cases f <;> exact ⟨rfl,Properties.define_iff.mp rfl,Properties.define_iff.mp rfl,
    Properties.define_iff.mp rfl,rfl,rfl,rfl,rfl,rfl,TargetSuper.heritage rfl,rfl⟩

theorem initialized (strict : Bool) :
    GlobalVar.Placed global deny strict (body cv) (key "Cv") reference (start .expression) ∧
    read (start .expression) (key "Cv") reference :=
  ⟨GlobalVar.placed _ rfl _,get_iff.mpr rfl⟩

def allocated (h : Store) := (h.allocate freshObject).2
def filled (h : Store) (o : Object) := h.setNode global o

def same (f : Form) (h : Store) (v : V) : Option Unit := do
  match f with
  | .declaration => pure ()
  | .expression =>
    let (.normal seen,_) ← Objects.get deny h global (key "Cv") (.object global) 1 | none
    guard (v = seen)

def store (f : Form) (site : Site) (h : Store) : Option (Outcome Unit V) := do
  let v ← captured f
  same f h v
  let k := key (f.slot site)
  let (.normal old,_) ← Objects.get deny h global k (.object global) 1 | none
  let t ← GlobalVar.write global h k old v
  pure (.normal .undef,t)

def constructorBody (f : Form) : FunctionNew.Base.Body Unit :=
  fun _ h => store f .ctor h

def invokes (f : Form) (self : ObjectId) : Calls Unit := fun i receiver args h =>
  let out : Option (Outcome Unit V) := do
    guard (receiver = Objects.Value.object self)
    match i,args with
    | 8,[] => store f .method h
    | 9,[] => store f .getter h
    | 10,[v] =>
      guard (v = num 1)
      store f .setter h
    | _,_ => none
  out.getD (.throwValue .undef,h)

def ConstructorStep (f : Form) (h : Store) (id : ObjectId) (t : Store) :=
  h.nodes.length = id ∧
  FunctionNew.Base.Constructed deny (constructorBody f) 0 7 h.nodes.length h
    (.normal (.object id),t) ∧
  t.node id = some freshObject ∧
  read t (key (f.slot .ctor)) reference

def MethodStep (f : Form) (h : Store) (id : ObjectId) (t : Store) :=
  Get deny h id m (.object id) 2 (.normal (.object 8),h) ∧
  invokes f id 8 (.object id) [] h = (.normal .undef,t) ∧
  read t (key (f.slot .method)) reference

def GetterStep (f : Form) (h : Store) (id : ObjectId) (t : Store) :=
  Get (invokes f id) h id x (.object id) 2 (.normal .undef,t) ∧
  read t (key (f.slot .getter)) reference

def SetterStep (f : Form) (h : Store) (id : ObjectId) (t : Store) :=
  Set (invokes f id) h id x (num 1) (.object id) 2 (.normal true,t) ∧
  read t (key (f.slot .setter)) reference ∧
  t.node id = some freshObject

end JsProof.Test262.ClassInnerName
