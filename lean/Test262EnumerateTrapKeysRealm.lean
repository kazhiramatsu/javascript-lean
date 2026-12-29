import ObjectProxyRecorder
import ObjectDescriptor
import Test262AssignSyntax

/-! A fresh ordinary target with a configurable property, two accessor
traps, and an accessor-backed array-like result. The descriptor map is
a closed object of data literals with unique keys. Only successful
lookups of own entries are admitted. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.EnumerateTrapKeys
open Objects Values Proxies.Recorder

def num (n : Nat) := Objects.Value.primitive (.number (Number.ofNat n))
def key (s : String) := Key.string (Assignments.ascii s)

structure Field where
  name : Key
  value : Nat
  enumerable : Bool
  configurable : Bool
  deriving Repr, Lean.ToExpr

def Field.fields (d : Field) : Objects.Properties.Fields :=
  {value := some (num d.value), enumerable := some d.enumerable, configurable := some d.configurable}

def Field.entry (d : Field) : Key × Descriptor := (d.name,d.fields.complete)

theorem completed (d : Field) :
    d.entry = (d.name,.data (num d.value) false d.enumerable d.configurable) := rfl

structure Route where
  getter : Text
  arrow : Text
  deriving Repr, Lean.ToExpr

structure Fixture where
  property : Key
  value : Bool
  size : Text
  names : List (Text × Key)
  table : List Field
  list : Route
  own : Route
  deriving Repr, Lean.ToExpr

def target : ObjectId := 2
def handler : ObjectId := 3
def proxy : ObjectId := 4
def arrayLike : ObjectId := 5

def blank : Object := {prototype := some 0}
def slot (i : Nat) := Descriptor.accessor (some i) none true true

def methods : Object :=
  (blank.put (key "ownKeys") (slot 6)).put (key "getOwnPropertyDescriptor") (slot 7)

def entries : Nat → List (Text × Key) → Object → Object
  | _,[],o => o
  | n,_ :: xs,o => entries (n+1) xs (o.put (Assign.indexKey n) (slot (9+n)))

def getters : Nat → List (Text × Key) → List (ObjectId × Getter)
  | _,[] => []
  | n,(name,k) :: xs => (9+n,.constant name (Objects.Enumerate.nameValue k)) :: getters (n+1) xs

def initial (f : Fixture) : Store :=
  let receiver := blank.put f.property (.fresh (.primitive (.flag f.value)))
  let list := entries 0 f.names (blank.put Assign.lengthKey (slot 8))
  let callbacks := (6,Getter.arrow f.list.getter f.list.arrow (.keys arrayLike)) ::
    (7,.arrow f.own.getter f.own.arrow (.own (f.table.map Field.entry))) ::
    (8,.constant f.size (num f.names.length)) :: getters 0 f.names
  ⟨[{},Arrays.build (some 0) 0 [],receiver,methods,{},list] ++
    List.replicate callbacks.length blank, { getters := callbacks }⟩

def traps : Proxies.Hooks State :=
  {Proxies.inert with
    link := fun _ i => if i == proxy then .live target handler else .ordinary
    lookup := fun h i m => match m with
      | .keys => Proxies.Recorder.lookup h i (key "ownKeys")
      | .own => Proxies.Recorder.lookup h i (key "getOwnPropertyDescriptor")
      | _ => (.typeError,h)
    keys := Proxies.Recorder.keys 32
    own := Proxies.Recorder.own}

def ops : Objects.Enumerate.Ops State :=
  ⟨Proxies.methods traps call, ⟨some 1,fun _ s => s⟩⟩

def collect (f : Fixture) :=
  Objects.Enumerate.run ops (initial f) (.enumerable .keys) (.object proxy)

end JsProof.Test262.EnumerateTrapKeys
