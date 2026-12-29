import Test262BoundInvocation
import Test262Methods
import ObjectBoundProperties
import ObjectIntegrityOrdinary

/-! A pristine realm projection for Object, Function, their prototype
objects and their prototype methods. Signatures come from the standard
table, independently of the observations. The Script cannot enumerate
these projected objects or inspect an omitted intrinsic field. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PrototypeGlobals
open Objects
open Values (Text Datum)
open DescriptorScripts (V)
open BoundProperties (info length name)

def root : ObjectId := 0
def parent : ObjectId := 1
def object : ObjectId := 2
def function : ObjectId := 3
def global : ObjectId := 4
def thrower : ObjectId := 5
def firstMethod : ObjectId := 6

def key (s : String) := Key.string (Assignments.ascii s)
def reference (i : ObjectId) := Descriptor.data (.object i) true false true

def methods (owner : String) :=
  (Properties.standard owner).filter fun m => m.owner == [owner,"prototype"]

def install : List Properties.Method → Nat → Object → Object
  | [],_,o => o
  | m::ms,i,o => install ms (i+1) (o.put (key m.key) (reference i))

def metadata (arity : Nat) (title : String) (proto : ObjectId) : Object :=
  {prototype := some proto,properties :=
    [(key "length",length arity),(key "name",name (Assignments.ascii title))]}

def builtin (m : Properties.Method) := metadata m.length m.name parent

def objectPrototype : Object :=
  install (methods "Object") firstMethod {properties := [(key "constructor",reference object)]}

def functionPrototype : Object :=
  let visible := (metadata 0 "" root).put (key "constructor") (reference function)
  let hidden := BoundProperties.intrinsic root thrower
  install (methods "Function") (firstMethod + (methods "Object").length)
    {visible with properties := visible.properties ++ hidden.properties}

def ctor (title : String) (proto : ObjectId) : Object :=
  (metadata 1 title parent).put (key "prototype") (.data (.object proto) false false false)

def globalObject : Object :=
  {prototype := some root, properties :=
    [(key "Object",reference object),(key "Function",reference function)]}

def nodes : List Object :=
  [objectPrototype,functionPrototype,ctor "Object" root,ctor "Function" parent,
   globalObject,metadata 0 "" parent] ++
    (methods "Object" ++ methods "Function").map builtin

structure State where
  locals : List (String × V) := []
  extras : List Text := []

abbrev World := Heap State
def initial : World := ⟨nodes,{}⟩

def callable (i : ObjectId) : Bool := i != root && i != global && i < nodes.length

def invoke : Calls State := fun _ _ _ h => (.typeError,h)

def read (h : World) (i : ObjectId) (k : Key) : Option V := do
  let (.normal v,_) ← Objects.get invoke h i k (.object i) h.nodes.length | none
  return v

theorem object_proto :
    initial.node root = some objectPrototype ∧ objectPrototype.prototype = none ∧
    read initial object (key "prototype") = some (.object root) ∧ callable root = false :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem function_proto :
    initial.node parent = some functionPrototype ∧ functionPrototype.prototype = some root ∧
    read initial function (key "prototype") = some (.object parent) ∧ callable parent = true :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem inherited_valueOf :
    functionPrototype.own (key "valueOf") = none ∧
    read initial parent (key "valueOf") = read initial root (key "valueOf") := ⟨rfl,rfl⟩

theorem ctor_prototype (s : String) (i : ObjectId) :
    (ctor s i).own (key "prototype") = some (.data (.object i) false false false) := rfl

theorem metadata_order (n : Nat) (s : String) (i : ObjectId) :
    (metadata n s i).creationOrder = [key "length",key "name"] := rfl

def realm : Boxing.Realm State := ⟨root,fun _ => none,fun s _ _ => s⟩

def tags : Tagging.Operations State where
  realm := realm
  brands := ⟨fun _ _ => false,fun _ _ => .ordinary⟩
  slots _ i := {callable := callable i}
  get h i k v := Objects.get invoke h i k v h.nodes.length

theorem tag_function :
    Tagging.Describes tags initial (.object parent)
      (.normal (.primitive (.text (Assignments.ascii "[object Function]"))),initial) :=
  Tagging.sound rfl

theorem tag_object :
    Tagging.Describes tags initial (.object root)
      (.normal (.primitive (.text (Assignments.ascii "[object Object]"))),initial) :=
  Tagging.sound rfl

end JsProof.Test262.PrototypeGlobals
