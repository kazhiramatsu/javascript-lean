import Test262GeneratorPause
import Test262GeneratorMethodState
import Test262GeneratorMetaRealm
import Test262SymbolIdentity
import ObjectCompoundEnv
import ObjectDefineProperty

/-!
Ordinary lexical and object environments for a yield operand. A
missing GetValue allocates a ReferenceError on the genuine constructor
chain of this projected realm. The iterator getter is defined through
ToPropertyDescriptor and OrdinaryDefineOwnProperty.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldOperand
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorControl (Flow)
open GeneratorMethod (Reply)
open GeneratorMeta (ascii)
open Objects.Compound

def root := 0
def globalId := 1
def referenceProto := 2
def referenceCtor := 3
def getter := 4
def spy := 5
def descriptor := 6
def nextFn := 7
def generatorProto := 8
def generatorId := 9
def iteratorKey := Key.symbol Symbols.Constant.iterator.id

structure Data where
  localValue : V := .undef
  withObject : Option ObjectId := none
  caught : V := .undef
  count : Nat := 0
  strict : Bool

abbrev World := Heap Data

def plain : Object := {prototype:=some root}
def constant (v : V) := Descriptor.data v false false false

def realm (strict : Bool) : World :=
  let r := plain.put (key "constructor") (.data (.object referenceCtor) true false true)
  let c := plain.put (key "prototype") (constant (.object referenceProto))
  let g := plain.put (key "ReferenceError") (.data (.object referenceCtor) true false true)
  let proto := plain.put (key "next") (.data (.object nextFn) true false true)
  ⟨[{}, g,r,c,plain,plain,plain.put (key "get") (.fresh (.object getter)),plain,proto,
    {prototype:=some generatorProto}],{strict}⟩

def calls : Calls Data := fun f receiver args h =>
  if f = getter ∧ receiver = .object spy ∧ args = [] ∧ h.extra.count = 0 then
    (.normal .undef,{h with extra:={h.extra with count:=h.extra.count+1}})
  else (.typeError,h)

def hooks : Properties.Hooks Data := ⟨calls,fun _ i => decide (i = getter)⟩

def read (h : World) (i : ObjectId) (k : Key) : Option V := do
  let (.normal v,t) ← Objects.get calls h i k (.object i) h.nodes.length | none
  guard (t.extra.count = h.extra.count)
  return v

def install (h : World) : Option World := do
  let (.normal (.object id),t) ← Properties.defineProperty .object hooks h h.nodes.length
    (.object spy) iteratorKey (.object descriptor) | none
  guard (id = spy)
  return t

def installed (strict : Bool) :=
  (realm strict).setNode spy (plain.put iteratorKey (.accessor (some getter) none false false))

theorem accessor (strict : Bool) :
    install (realm strict) = some (installed strict) ∧
    (installed strict).extra.count = 0 ∧
    Get calls (installed strict) spy iteratorKey (.object spy) (installed strict).nodes.length
      (.normal .undef,{installed strict with extra:={strict,count:=1}}) :=
  ⟨rfl,rfl,get_iff.mpr rfl⟩

def createError (h : World) : V × World :=
  let (id,t) := h.allocate {prototype:=some referenceProto}
  (.object id,t)

def context (text : Text) (strict : Bool) : Env.Context Data where
  name := text
  strict := strict
  unscopables := Symbols.Constant.unscopables.id
  calls := calls
  load h i := if i = 0 then some h.extra.localValue else none
  store _ _ _ := none
  referenceError := createError

def binding (h : World) : List Env.Record :=
  match h.extra.withObject with
  | none => [.frame 0]
  | some i => [.object i true,.frame 0]

def value (h : World) : Option (V × World) := do
  let c := context (ascii "x") h.extra.strict
  let (.normal record,t) ← Env.resolve c h (binding h) | none
  let (.normal (_,x),u) ← Env.read c t record | none
  return (x,u)

def missing (h : World) : Option (V × World) := do
  let c := context (ascii "test262unresolvable") h.extra.strict
  let (.normal none,t) ← Env.resolve c h [.object globalId false] | none
  let (.throwValue e,u) ← Env.read c t none | none
  return (e,u)

theorem outside (strict : Bool) (x : V) :
    let h := {realm strict with extra:={strict,localValue:=x}}
    value h = some (x,h) := rfl

theorem unbound (strict : Bool) :
    missing (realm strict) = some (createError (realm strict)) ∧
    read (createError (realm strict)).2 (realm strict).nodes.length (key "constructor") =
      some (.object referenceCtor) := ⟨rfl,rfl⟩

end JsProof.Test262.YieldOperand
