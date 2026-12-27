import Test262ObjectTagSyntax

/-!
A single realm projects the relevant intrinsic prototypes, constructors,
methods and accessor identities. User objects receive monotonically fresh
identities. Callable proxy and primitive wrapper slots remain distinct
from the public prototype graph.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectTag
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (Brand)
open ObjectLineage (globalId objectParent functionParent)
open Tagging (Slots tagKey)
def stringMethod := 48
def iteratorPrototype := 59
def generatorBase := 64
def generatorInstance := 65
def asyncBase := 66
def generatorConstructor := 67
def asyncConstructor := 68
def iteratorGetter := 69
def iteratorSetter := 70
def testPrototype := 75
def testConstructor := 76
def iteratorKey := Key.symbol 4

def Native.prototype : Native → ObjectId
  | .object => Brand.ordinary.prototype
  | .boolean => Brand.boolean.prototype
  | .number => Brand.number.prototype
  | .string => Brand.string.prototype
  | .symbol => Brand.symbol.prototype
  | .bigint => Brand.bigint.prototype
  | .function => Brand.function.prototype
  | .array => Brand.array.prototype
  | .date => ObjectLineage.extraPrototype 0
  | .regexp => ObjectLineage.extraPrototype 1
  | .error => ObjectLineage.extraPrototype 2
  | .map => 49
  | .set => 50
  | .weakMap => 51
  | .weakSet => 52
  | .promise => 53

def ordinary : Object := {prototype := objectParent}
def methodLink (fn : ObjectId) := Descriptor.data (.object fn) true false true
def tagged (o : Object) (name : String) := o.put tagKey (.data (str name) false false true)

def decorate (id : ObjectId) (o : Object) : Object :=
  if id == Brand.ordinary.prototype then o.put (key "toString") (methodLink stringMethod)
  else if id == Brand.symbol.prototype then o.put tagKey (PrimitiveSurface.metadata .symbol)
  else if id == Brand.bigint.prototype then o.put tagKey (PrimitiveSurface.metadata .bigInt)
  else if id == ObjectLineage.mathId then o.put tagKey (PrimitiveSurface.metadata .math)
  else if id == ObjectLineage.jsonId then o.put tagKey (PrimitiveSurface.metadata .json)
  else if id == Brand.array.prototype then o.put iteratorKey (methodLink 71)
  else if id == Brand.string.prototype then o.put iteratorKey (methodLink 72)
  else if id == Brand.symbol.ctor then
    (o.put (key "toStringTag") (.data (.symbol 0) false false false)).put
      (key "iterator") (.data (.symbol 4) false false false)
  else o

def decorated (i : Nat) : List Object → List Object
  | [] => []
  | o::os => decorate i o :: decorated (i+1) os

def collection (title : String) (ctor : ObjectId) (iter : Option ObjectId) : Object :=
  let o := tagged (ordinary.put (key "constructor") (methodLink ctor)) title
  match iter with
  | none => o
  | some fn => o.put iteratorKey (methodLink fn)

def constructor (proto : ObjectId) (n : Nat) (base := Brand.function.prototype) : Object :=
  ({(ObjectBox.functionObject n) with prototype := some base} : Object).put (key "prototype")
    (.data (.object proto) false false false)

def iterator (title : String) :=
  tagged {prototype := some iteratorPrototype} title

def generatorProto : Object :=
  let base : Object := {prototype := functionParent}
  let base := base.put (key "constructor") (.data (.object generatorConstructor) false false true)
  tagged (base.put (key "prototype") (.data (.object generatorInstance) false false true))
    "GeneratorFunction"

def generatorInstanceProto : Object :=
  let base : Object := {prototype := some iteratorPrototype}
  tagged (base.put (key "constructor") (.data (.object generatorBase) false false true)) "Generator"

def asyncProto : Object :=
  let base : Object := {prototype := functionParent}
  tagged (base.put (key "constructor") (.data (.object asyncConstructor) false false true))
    "AsyncFunction"

def additional : List Object :=
  let fn := ObjectBox.functionObject
  [fn 0,
   collection "Map" 54 (some 73),collection "Set" 55 (some 74),
   collection "WeakMap" 56 none,collection "WeakSet" 57 none,collection "Promise" 58 none,
   constructor 49 0,constructor 50 0,constructor 51 0,constructor 52 0,constructor 53 1,
   ordinary.put tagKey (.accessor (some iteratorGetter) (some iteratorSetter) false true),
   iterator "Array Iterator",iterator "String Iterator",iterator "Map Iterator",iterator "Set Iterator",
   generatorProto,generatorInstanceProto,asyncProto,
   constructor generatorBase 1 Brand.function.ctor,constructor asyncBase 1 Brand.function.ctor,
   fn 0,fn 1,fn 0,fn 0,fn 0,fn 0,
   ordinary.put (key "constructor") (methodLink testConstructor),constructor testPrototype 1]

inductive Shape where
  | plain | args | native (ctor : Native) | lambda (fn : Lambda) | action | proxy (callable : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Callback where
  | getter (body : Getter)
  | revoke (proxy : ObjectId)
  | selfRevoke (handle : String)
  deriving Repr, Lean.ToExpr

inductive Event where
  | callback (fn : ObjectId) (receiver : V) (args : List V)
  | revoke (proxy : ObjectId)
  | tag (receiver : V) (completion : Objects.Completion V)
  | same (lhs rhs : V)
  | caught (testError : Bool)
  | executor (fn : ObjectId) (promise : ObjectId)
  deriving Repr, Lean.ToExpr

structure State where
  lexicals : List (String × Option V) := []
  shapes : List (ObjectId × Shape) := []
  callbacks : List (ObjectId × Callback) := []
  links : List (ObjectId × ObjectId × ObjectId) := []
  handles : List ObjectId := []
  revoked : List ObjectId := []
  nextSymbol : Nat := 13
  invalid : Bool := false
  events : List Event := []
  deriving Repr, Lean.ToExpr

abbrev World := Heap State
abbrev Response := Outcome State V
abbrev ResultOf := Option Response

def initial : World :=
  ⟨decorated 0 ObjectLineage.initial.nodes ++ additional,{}⟩

def builtShape (i : ObjectId) : Shape :=
  if i == Brand.boolean.prototype then .native .boolean
  else if i == Brand.number.prototype then .native .number
  else if i == Brand.string.prototype then .native .string
  else if i == Brand.array.prototype then .native .array
  else if i == Brand.function.prototype || (8 ≤ i && i ≤ 23) ||
      (38 ≤ i && i ≤ stringMethod) || (54 ≤ i && i ≤ 58) ||
      (generatorConstructor ≤ i && i ≤ 74) || i == testConstructor then .action
  else .plain

def shape (h : World) (i : ObjectId) : Shape :=
  match h.extra.shapes.find? (fun p => p.1 == i) with
  | some (_,s) => s
  | none => builtShape i

def Shape.slots : Shape → Slots
  | .args => {arguments := true}
  | .native .boolean => {booleanData := true}
  | .native .number => {numberData := true}
  | .native .string => {stringData := true}
  | .native .error => {errorData := true}
  | .native .date => {dateValue := true}
  | .native .regexp => {regExpMatcher := true}
  | .lambda _ | .action => {callable := true}
  | .proxy b => {callable := b}
  | _ => {}

def remember (s : State) (i : ObjectId) (v : V) : State :=
  let ctor := match v with
    | .primitive (.number _) => Native.number
    | .primitive (.flag _) => .boolean
    | .primitive (.text _) => .string
    | .primitive (.big _) => .bigint
    | .symbol _ => .symbol
    | _ => .object
  {s with shapes := (i,.native ctor)::s.shapes}

def realm : Boxing.Realm State := ⟨Brand.ordinary.prototype,ObjectBox.realm.wrapperPrototype,remember⟩

def link (h : World) (i : ObjectId) : Proxies.Link :=
  if h.extra.revoked.contains i then .revoked
  else match h.extra.links.find? (fun p => p.1 == i) with
    | some (_,target,handler) => .live target handler
    | none => .ordinary

def callable (h : World) (id : ObjectId) := (shape h id).slots.callable

def brands : Arrays.Brands State where
  array := fun h i => decide (shape h i = .native .array)
  proxy := link

def allocate (h : World) (o : Object) (kind := Shape.plain) : V × World :=
  let t := (h.allocate o).2
  (.object h.nodes.length,{t with extra := {t.extra with shapes := (h.nodes.length,kind)::t.extra.shapes}})

def record (h : World) (e : Event) : World :=
  {h with extra := {h.extra with events := e::h.extra.events}}
end JsProof.Test262.ObjectTag
