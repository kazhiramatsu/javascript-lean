import Test262AssignmentCloseRead

/-!
Allocate the empty user constructor and its instance prototype. Store
the actual identities of the setter, iterator methods and optional getter.
Reserve symbol zero for the well-known iterator key.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentClose
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Assignment
open CompoundAccess (require_eq)

def iteratorKey := Key.symbol 0
def counter := "returnGetterCalled"

def function (h : World) (n : Nat) : ObjectId × World :=
  let (i,t) := h.allocate (ObjectBox.functionObject n)
  (i,{t with extra := {t.extra with functions := (i,.undef)::t.extra.functions}})

inductive Entry where
  | initializer (thrower : ObjectId)
  | setter (target setter : ObjectId)

structure Frame where
  constructorId : ObjectId
  entry : Entry

def globalThis := ObjectBox.initial.nodes.length

def start (kind : Trigger) : Option (Frame × World) := do
  let h : World := {ObjectBox.initial with extra := {symbols := 1}}
  let (_,h) := h.allocate {prototype := some ObjectBox.Brand.ordinary.prototype}
  let (.object ctor,h) := ObjectBox.generated h .undef | none
  match kind with
  | .initializer =>
    let (.object thrower,h) := ObjectBox.generated h .undef | none
    return (⟨ctor,.initializer thrower⟩,h)
  | .setter =>
    let (setter,h) := function h 1
    let (target,h) := h.allocate {
      prototype := some ObjectBox.Brand.ordinary.prototype
      properties := [(key "a",.accessor none (some setter) true true)]}
    return (⟨ctor,.setter target setter⟩,h)

def construct (ctor : ObjectId) (h : World) : Outcome State V :=
  match ObjectBox.read h ctor (key "prototype"),ObjectBox.functionResult h ctor with
  | some (.object proto),some (.primitive .undef) =>
    let (err,t) := h.allocate {prototype := some proto}
    (.throwValue (.object err),t)
  | _,_ => (.typeError,h)

def targetCall (f : Frame) : Calls State := fun fn receiver args h =>
  match f.entry with
  | .initializer trigger =>
    if fn == trigger && args.isEmpty then construct f.constructorId h
    else (.typeError,h)
  | .setter target setter =>
    if fn == setter && decide (receiver = .object target) && args.length == 1 then
      construct f.constructorId h
    else (.typeError,h)

inductive Cleanup where
  | fail (message : Text)
  | invalid (value : V)

structure Iterator where
  id : ObjectId
  self : ObjectId
  next : ObjectId
  getter : Option (ObjectId × Text)

def install (h : World) (cleanup : Cleanup) : Iterator × World :=
  let (self,h) := function h 0
  let (next,h) := function h 0
  let (getterInfo,slot,h) := match cleanup with
    | .fail reason =>
      let (getter,h) := function h 0
      (some (getter,reason),Descriptor.accessor (some getter) none true true,h)
    | .invalid value => (none,Descriptor.fresh value,h)
  let (id,h) := h.allocate {
    prototype := some ObjectBox.Brand.ordinary.prototype
    properties := [(iteratorKey,.fresh (.object self)),(key "next",.fresh (.object next)),
      (Closing.returnKey,slot)]}
  (⟨id,self,next,getterInfo⟩,h)

def getterCall (h : World) (reason : Text) : Outcome State V :=
  match ObjectBox.lookup h counter with
  | none => (.typeError,h)
  | some n => match ObjectBox.plus n (num 1) with
    | none => (.typeError,h)
    | some m => (.throwValue (.primitive (.text reason)),put h counter m)

def Iterator.call (it : Iterator) : Calls State := fun fn receiver args h =>
  if decide (receiver = .object it.id) && args.isEmpty && ObjectBox.callable h fn then
    if fn == it.self then (.normal receiver,h)
    else if fn == it.next then
      let (v,t) := ObjectBox.literalObject h [(key "done",flag false)]
      (.normal v,t)
    else match it.getter with
      | some (getter,reason) =>
        if fn == getter then getterCall h reason else (.typeError,h)
      | none => (.typeError,h)
  else (.typeError,h)

def Iterator.hooks (it : Iterator) : Closing.Hooks State := ⟨it.call,ObjectBox.callable⟩

theorem getter_increment (h : World) (reason : Text)
    {old next : V} (known : ObjectBox.lookup h counter = some old)
    (add : ObjectBox.plus old (num 1) = some next) :
    getterCall h reason = (.throwValue (.primitive (.text reason)),put h counter next) := by
  rw [getterCall,known]
  dsimp only
  rw [add]

theorem constructor_throw {ctor proto : ObjectId} {h : World}
    (prototype : ObjectBox.read h ctor (key "prototype") = some (.object proto))
    (empty : ObjectBox.functionResult h ctor = some .undef) :
    construct ctor h = (.throwValue (.object h.nodes.length),
      (h.allocate {prototype := some proto}).2) := by
  rw [construct,prototype,empty]
  rfl
end JsProof.Test262.AssignmentClose
