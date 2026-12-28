import Test262ComputedAccessSyntax
import Test262ComputedReservedDefine

/-!
Each definition allocates a distinct closure. Ordinary descriptor updates preserve any opposite half and keep the key's first position. The call trace records original receivers, RHS arguments and counter values. An unsupported call or inexact increment poisons acceptance.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedAccess
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open Objects.Properties (Fields)
open ComputedOrder (Atom)
open JsProof.Test262.Runtime (Tokens Lexeme)

structure Event where
  closure : ObjectId
  self : Objects.Value
  args : List Objects.Value
  before : Nat
  deriving Repr, DecidableEq

structure State where
  count : Nat := 0
  closures : List (ObjectId × Code) := []
  trace : List Event := []
  supported : Bool := true
  deriving Repr

abbrev Store := Heap State

def push (h : Store) (id : ObjectId) (self : Objects.Value)
    (args : List Objects.Value) : Store :=
  {h with extra := {h.extra with trace := ⟨id,self,args,h.extra.count⟩::h.extra.trace}}

def touched (h : Store) (id : ObjectId) (self arg : Objects.Value) : Store :=
  let logged := push h id self [arg]
  {logged with extra := {logged.extra with
    count := h.extra.count + 1
    supported := h.extra.supported && decide (h.extra.count < 9007199254740991)}}

def invoke : Objects.Calls State := fun id self args h =>
  match Classes.lookup id h.extra.closures,args with
  | some (.read v),[] => (.normal (value v),push h id self [])
  | some .touch,[arg] => (.normal .undef,touched h id self arg)
  | some (.unreachable _),_ =>
    let (err,next) := (push h id self args).allocate {}
    (.throwValue (.object err),next)
  | _,_ => (.normal .undef,{h with extra := {h.extra with supported := false}})

def accessor (setter enumerable : Bool) (id : ObjectId) : Fields :=
  if setter then
    {setter := some (some id),enumerable := some enumerable,configurable := some true}
  else
    {getter := some (some id),enumerable := some enumerable,configurable := some true}

theorem last (o : Object) {k g s e}
    (hit : o.own k = some (.accessor g s e true)) (setter enumerable : Bool) (id : ObjectId) :
    ∃ after, Objects.Properties.define o k (accessor setter enumerable id) = some after ∧
      after.creationOrder = o.creationOrder ∧
      after.own k = some (.accessor (if setter then g else some id)
        (if setter then some id else s) enumerable true) := by
  let d := accessor setter enumerable id
  let after := Objects.Properties.install o k (d.merge (.accessor g s e true))
  have valid : d.valid = true := by cases setter <;> rfl
  have ok : Objects.Properties.define o k d = some after :=
    (Objects.Properties.update_iff hit).mpr ⟨valid,.inl rfl,rfl⟩
  refine ⟨after,ok,?_,?_⟩
  · rw [(Objects.Properties.define_iff.mp ok).ordered,hit]
    rfl
  · rw [show after = _ from rfl,Objects.Properties.install_own]
    cases setter <;> rfl

def put (h : Store) (obj : ObjectId) (k : Key) (d : Fields) : Option Store := do
  let old ← h.node obj
  let after ← Objects.Properties.define old k d
  pure (h.setNode obj after)

structure Layout where
  ctor : Option ObjectId
  owner : ObjectId
  deriving Repr

def begin (h : Store) (g : Group) : Option (Layout × Store) := do
  if g.isClass then
    let (c,h) := h.allocate {}
    let (p,h) := h.allocate {}
    let h ← put h c (.string ((bytes "length").map Char.toNat))
      (.full (.data (.primitive (.number (.ofNat 0))) false false true))
    let h ← put h c (.string ((bytes "name").map Char.toNat))
      (.full (.data (.primitive (.text ((bytes g.binding).map Char.toNat))) false false true))
    let h ← put h c ComputedReserved.Name.prototype.key
      (.full (.data (.object p) false false false))
    let h ← put h p ComputedReserved.Name.ctor.key
      (.full (.data (.object c) true false true))
    pure (⟨some c,p⟩,h)
  else
    let (o,h) := h.allocate {}
    pure (⟨none,o⟩,h)

def define (setter : Bool) (f : Layout) (h : Store) (e : Entry) : Option Store := do
  let k ← key e.name
  let (id,next) := h.allocate {}
  let h := {next with extra := {next.extra with closures := (id,e.code)::next.extra.closures}}
  put h f.owner k (accessor setter f.ctor.isNone id)

def build (setter : Bool) (f : Layout) (h : Store) : List Entry → Option Store
  | [] => some h
  | e::xs => do build setter f (← define setter f h e) xs

def receiver (f : Layout) (h : Store) : Option (ObjectId × Store) := do
  match f.ctor with
  | none => pure (f.owner,h)
  | some c =>
    let (.normal (.object p),h) ←
      Objects.get invoke h c ComputedReserved.Name.prototype.key (.object c) h.nodes.length | none
    pure (h.allocate {prototype := some p})

end JsProof.Test262.ComputedAccess
