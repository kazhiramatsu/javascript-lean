import Test262StringGetMethodList
import ObjectStringDispatch

/-! The maker evaluates a computed name, captures the actual argument in
an own data property and installs a new ordinary toString method. There
are no accessors or callable arguments in this restricted language. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.StringGetMethod
open Objects
open Objects.Iteration
open Objects.RegExpReceiver (Method)
open SpeciesMeta (Family World root base fnProto symbol sees seen)
open PrimitiveHome (key)
open Symbols (Constant)
open Values (Text Datum Number)
open Objects.Strings

def builtin : Method → Protocol.Method
  | .matching => .matching
  | .replace => .replace
  | .search => .search
  | .split => .split

def symbolId : Protocol.Hook → SymbolId
  | .matching => Constant.matching.id
  | .matchAll => Constant.matchAll.id
  | .replace => Constant.replace.id
  | .search => Constant.search.id
  | .split => Constant.split.id

def text (s : Text) := Objects.Value.primitive (.text s)

structure Maker where
  method : Method
  query : Text
  deriving Lean.ToExpr

def Maker.key (f : Maker) := RegExpReceiver.slot f.method

def node (f : Maker) (v : Objects.Value) (fn : ObjectId) : Object :=
  {prototype := some base, properties :=
    [(f.key,.fresh v),(Conversion.toStringKey,.fresh (.object fn))]}

def methodObject := GeneratorMeta.fn fnProto "toString" 0

def fresh (h : World) := h.nodes.length
def created (f : Maker) (h : World) (v : Objects.Value) :=
  let h' := (h.allocate (node f v (fresh h+1))).2
  (h'.allocate methodObject).2

def Request (f : Maker) (i : ObjectId) (s : Text) (arg : Objects.Value) : Protocol.Input :=
  ⟨builtin f.method,text s,.object i,arg⟩

def callable (i : ObjectId) (_ : World) (v : Objects.Value) := decide (v = .object (i+1))

def readValue (h : World) (i : ObjectId) (k : Key) :=
  (Indexed.read h i k).map (fun v => (Completion.normal v,h))

def conversion (f : Maker) (i : ObjectId) : Conversion.Operations Unit where
  get := readValue
  callable := callable i
  call h fn self args :=
    if fn = .object (i+1) ∧ self = .object i ∧ args = [] then some (.normal (text f.query),h)
    else none

def ops (f : Maker) (i : ObjectId) : Protocol.Ops Unit where
  strings :=
    { codec := ⟨fun _ => none,fun _ => none,fun _ => none⟩
      conversion := conversion f i
      toPrimitive := Constant.toPrimitive.id
      isRegExp := fun _ _ => none }
  symbol := symbolId
  primitiveGet := fun _ _ _ => none

theorem computed (f : Maker) (i : ObjectId) (s : Text) (arg : Objects.Value) :
    Protocol.key (ops f i) (Request f i s arg) = f.key := by
  cases f with | mk m q => cases m <;> rfl

theorem lookup {h : World} (ok : Indexed.read h i k = some v) :
    readValue h i k = some (.normal v,h) ∧
    (∀ call, Get call h i k (.object i) h.nodes.length (.normal v,h)) :=
  ⟨by rw [readValue,ok]; rfl,Indexed.get_data ok⟩

def bound (f : Maker) (h : World) (v : Objects.Value) :=
  let i := fresh h
  let t := created f h v
  let name := RegExpReceiver.member f.method
  sees h root (key "Symbol") (.object symbol) &&
    sees h symbol (key name.name) (.symbol name.id) &&
    decide (t.node i = some (node f v (i+1))) &&
    decide (t.node (i+1) = some methodObject) &&
    decide (Indexed.read t i f.key = some v) &&
    !callable i t v

structure Bound (f : Maker) (h : World) (v : Objects.Value) : Prop where
  factory : IntrinsicOwn.Reads h root (key "Symbol") (.object symbol)
  token : let c := RegExpReceiver.member f.method
          IntrinsicOwn.Reads h symbol (key c.name) (.symbol c.id)
  object : (created f h v).node (fresh h) = some (node f v (fresh h+1))
  method : (created f h v).node (fresh h+1) = some methodObject
  read : Indexed.read (created f h v) (fresh h) f.key = some v
  inactive : callable (fresh h) (created f h v) v = false

theorem bound_ok (ok : bound f h v = true) : Bound f h v := by
  obtain ⟨a,inactive⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨b,read⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨c,fn⟩ := Bool.and_eq_true_iff.mp b
  obtain ⟨d,obj⟩ := Bool.and_eq_true_iff.mp c
  obtain ⟨fac,token⟩ := Bool.and_eq_true_iff.mp d
  exact ⟨seen fac,seen token,of_decide_eq_true obj,of_decide_eq_true fn,
    of_decide_eq_true read,(Bool.not_eq_true' _).mp inactive⟩

end JsProof.Test262.StringGetMethod
