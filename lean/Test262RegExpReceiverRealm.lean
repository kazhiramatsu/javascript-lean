import Test262SpeciesMeta
import ObjectRegExpReceiver
import ObjectIndexedForEach
import ObjectFunctionDispatch

/-! Extend the pristine realm with the RegExp methods, the inherited
Function.prototype.call and the built-in Array values iterator. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 21000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpReceiver
open Objects
open Objects.Iteration
open Objects.RegExpReceiver (Method primitive Rejects)
open SpeciesMeta (Family World root base fnProto symbol sees seen refers)
open PrimitiveHome (key)
open IntrinsicOwn (Reads)
open Symbols (Constant)
open Values (Datum)

def methods : List Method := [.matching,.replace,.search,.split]

def member : Method → Constant
  | .matching => .matching
  | .replace => .replace
  | .search => .search
  | .split => .split

def ordinal : Method → Nat
  | .matching => 0
  | .replace => 1
  | .search => 2
  | .split => 3

def entryId (m : Method) := SpeciesMeta.initial.nodes.length + ordinal m
def callId := SpeciesMeta.initial.nodes.length + 4
def valuesId := callId + 1
def slot (m : Method) := Key.symbol (member m).id
def iterKey := Key.symbol Constant.iterator.id
def methodNode (m : Method) : Object :=
  GeneratorMeta.fn fnProto ("[Symbol." ++ (member m).name ++ "]")
    (match m with | .matching | .search => 1 | .replace | .split => 2)

def linked (i : ObjectId) := Descriptor.data (.object i) true false true

def prototype : Object :=
  {Family.regexp.prototype with properties :=
    Family.regexp.prototype.properties ++ methods.map (fun m => (slot m,linked (entryId m)))}

def initial : World :=
  let arr := Family.array.prototype.put iterKey (linked valuesId)
  let fn := (PrimitiveHome.contents .current .functionProto).put (key "call") (linked callId)
  let h := SpeciesMeta.initial.setNode fnProto fn
  let t := (h.setNode Family.array.proto arr).setNode Family.regexp.proto prototype
  {t with nodes := t.nodes ++ methods.map methodNode ++
    [GeneratorMeta.fn fnProto "call" 1,GeneratorMeta.fn fnProto "values" 0]}

theorem installed (m : Method) :
    initial.node Family.regexp.proto = some prototype ∧
    prototype.own (slot m) = some (linked (entryId m)) ∧
    initial.node (entryId m) = some (methodNode m) := by
  cases m <;> exact ⟨rfl,rfl,rfl⟩

def resolves (h : World) (m : Method) :=
  refers h .regexp &&
  sees h Family.regexp.id (key "prototype") (.object Family.regexp.proto) &&
  sees h root (key "Symbol") (.object symbol) &&
  sees h symbol (key (member m).name) (.symbol (member m).id) &&
  sees h Family.regexp.proto (slot m) (.object (entryId m)) &&
  decide (h.node (entryId m) = some (methodNode m)) &&
  decide (Indexed.read h (entryId m) (key "call") = some (.object callId))

structure Resolved (h : World) (m : Method) : Prop where
  ctor : Reads h root (key "RegExp") (.object Family.regexp.id)
  proto : Reads h Family.regexp.id (key "prototype") (.object Family.regexp.proto)
  factory : Reads h root (key "Symbol") (.object symbol)
  token : Reads h symbol (key (member m).name) (.symbol (member m).id)
  method : Reads h Family.regexp.proto (slot m) (.object (entryId m))
  builtin : h.node (entryId m) = some (methodNode m)
  call : ∀ invoke, Get invoke h (entryId m) (key "call") (.object (entryId m))
    h.nodes.length (.normal (.object callId),h)

theorem resolved (ok : resolves h m = true) : Resolved h m := by
  obtain ⟨f,found⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨e,node⟩ := Bool.and_eq_true_iff.mp f
  obtain ⟨d,which⟩ := Bool.and_eq_true_iff.mp e
  obtain ⟨c,value⟩ := Bool.and_eq_true_iff.mp d
  obtain ⟨b,ctor⟩ := Bool.and_eq_true_iff.mp c
  obtain ⟨lookup,proto⟩ := Bool.and_eq_true_iff.mp b
  exact ⟨seen lookup,seen proto,seen ctor,seen value,seen which,
    of_decide_eq_true node,Indexed.get_data (of_decide_eq_true found)⟩

end JsProof.Test262.RegExpReceiver
