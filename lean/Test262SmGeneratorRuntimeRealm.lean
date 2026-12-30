import Test262GeneratorMetaGraph
import ObjectKeys

/-!
A strict ordinary function and a generator have distinct internal slots. Each generator function has its own fresh prototype. Array values creates an Array Iterator whose prototype inherits from the same Iterator prototype as the shared generator object prototype. Unused intrinsic slots are projected out.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmGeneratorRuntime
open Objects
open Values (Text Number)
open GeneratorMeta

def ownRoot : Object :=
  {properties := [(key "__proto__",.accessor (some 12) none false true)]}

def fnRoot :=
  fn objectProto "" 0 [hidden "constructor" (.object functionCtor) true,
    (key "caller",poison),(key "arguments",poison),hidden "toString" (.object 11) true]

def initial : World :=
  let base := (intrinsicHeap.setNode 0 ownRoot).setNode 1 fnRoot
  { helpers := .plain
    heap := ⟨base.nodes ++ [fn 1 "toString" 0, fn 1 "get __proto__" 0,
      {prototype := some iteratorProto},fn 1 "values" 0,
      {prototype := some 0,properties := [(.symbol 1,.data (.object 14) true false true)]}], ()⟩
    slots := [(11,.builtIn),(12,.builtIn),(14,.builtIn)] }

def calls : Calls Unit := fun id receiver _ h =>
  if id = 12 then
    match receiver with
    | .object i =>
      match h.node i with
      | some o => (.normal ((o.prototype.map Value.object).getD (.primitive .null)),h)
      | none => (.typeError,h)
    | _ => (.typeError,h)
  else (.typeError,h)

def one : Code := ⟨[],.yieldNumber 1⟩

def declared := ((initial.ordinary "f").2.generator "g" one).2

def Data (w : World) (i : Nat) (k : Key) (val : V) :=
  Get calls w.heap i k (.object i) 12 (.normal val,w.heap)

structure Roots (w : World) : Prop where
  ordinary : w.role 17 = .ordinary
  generator : w.role 19 = .generator one
  parent : w.parent 19 = some (.object generatorBase)
  constructor : Data w generatorBase (key "constructor") (.object generatorCtor)
  objectProtoRead : Data w generatorBase (key "prototype") (.object generatorProto)
  generated : Data w 19 (key "prototype") (.object 18)
  base : Data w generatorCtor (key "prototype") (.object generatorBase)
  ancestor : w.parent generatorCtor = some (.object functionCtor)
  function : Data w functionCtor (key "prototype") (.object functionProto)
  functionParent : w.parent 17 = some (.object functionProto)
  common : w.parent generatorBase = some (.object functionProto)
  special : generatorBase ≠ functionProto
  builtin : w.role 11 = .builtIn
  text : Data w 19 (key "toString") (.object 11)

theorem declared_roots : Roots declared :=
  ⟨rfl,rfl,rfl,data_get (h:=declared) rfl _,data_get (h:=declared) rfl _,
    data_get (h:=declared) rfl _,data_get (h:=declared) rfl _,rfl,
    data_get (h:=declared) rfl _,rfl,rfl,by decide,rfl,data_get (h:=declared) rfl _⟩

def Instance (w : World) (id ctor p : Nat) (b : Bool) :=
  (w.role ctor).callable = true ∧ Data w ctor (key "prototype") (.object p) ∧
  Chain w.heap p id 12 b ∧ w.instanceTest (.object id) ctor = some b

theorem instance_of (w : World) (id ctor p : Nat) (b : Bool)
    (funct : (w.role ctor).callable = true)
    (proto : w.data ctor (key "prototype") = some (.object p))
    (walk : ancestor w.heap p id 12 = some b)
    (yes : w.instanceTest (.object id) ctor = some b) :
    Instance w id ctor p b := ⟨funct,data_get proto _,ancestor_iff.mp walk,yes⟩

structure Tests (w : World) : Prop where
  instanceG : Instance w 19 generatorCtor generatorBase true
  functionG : Instance w 19 functionCtor functionProto true
  functionF : Instance w 17 functionCtor functionProto true
  instanceF : Instance w 17 generatorCtor generatorBase false
  objectP : Instance w 18 functionCtor functionProto false

theorem tested : Tests declared := by
  constructor <;> exact instance_of _ _ _ _ _ rfl rfl rfl rfl

def empty := (declared.generator "" {}).2
def array := (empty.fresh .plain {prototype := some 15}).2
def iter := (array.fresh .plain {prototype := some 13}).2
def other := (iter.generator "" one).2

structure Relations : Prop where
  parent : empty.parent 21 = some (.object generatorBase)
  values : Data array 22 (.symbol 1) (.object 14)
  role : array.role 14 = .builtIn
  iterator : iter.parent 23 = some (.object 13)
  common : iter.parent 13 = some (.object iteratorProto)
  parentG : iter.parent generatorProto = some (.object iteratorProto)
  parentOther : Data other 25 (key "prototype") (.object 24)
  object : other.parent 24 = some (.object generatorProto)
  prototype : declared.parent 18 = some (.object generatorProto)
  legacy : Data declared 18 (key "__proto__") (.object generatorProto)
  inherited : Data declared generatorProto (key "constructor") (.object generatorBase)
  baseType : declared.typeof (.object generatorBase) = "object"
  objectType : declared.typeof (.object 18) = "object"

theorem related : Relations :=
  ⟨rfl,data_get (h:=array) rfl _,rfl,rfl,rfl,rfl,data_get (h:=other) rfl _,rfl,rfl,
    get_iff.mpr rfl,data_get (h:=declared) rfl _,rfl,rfl⟩

theorem generator_prototypes {w : World} {i o} (seen : w.heap.node i = some o) :
    let (a,h) := w.generator "" {}
    let (b,t) := h.generator "" {}
    let (c,u) := t.generator "" {}
    ∃ x y z, Data h a (key "prototype") (.object x) ∧
      Data t b (key "prototype") (.object y) ∧ x ≠ y ∧
      Data u c (key "prototype") (.object z) ∧ z ≠ i ∧ u.heap.node i = some o := by
  have read (s : World) :
      let (j,next) := s.generator "" {}
      ∃ p, Data next j (key "prototype") (.object p) ∧
        next.heap.node p = some prototypeObject ∧ s.heap.node p = none := by
    obtain ⟨p,_,fresh,_,h,atFn,_,_⟩ := generated s "" {}
    exact ⟨p,⟨_,.own atFn (generator_slot _ _ _),.data⟩,h,fresh⟩
  have kept (s : World) (old : s.heap.node i = some o) :
      (s.generator "" {}).2.heap.node i = some o :=
    Heap.allocate_preserves (Heap.allocate_preserves old prototypeObject) _
  let h := (w.generator "" {}).2
  let t := (h.generator "" {}).2
  obtain ⟨x,sx,first,_⟩ := read w
  obtain ⟨y,sy,_,second⟩ := read h
  obtain ⟨z,sz,_,third⟩ := read t
  have here := kept h (kept w seen)
  exact ⟨x,y,z,sx,sy,different_nodes first second,sz,(different_nodes here third).symm,kept t here⟩

end JsProof.Test262.SmGeneratorRuntime
