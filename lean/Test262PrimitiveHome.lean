import Test262BigIntMethod

/-! A projection of pristine BigInt and Symbol intrinsics. Each host realm
has a disjoint block of object identities. Reads project the same
prototype and method identities as the intrinsic table. The well-known
symbol is shared between the realms. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.PrimitiveHome
open Objects
open BigIntMethod (Origin Method)

inductive Slot where
  | global | object | big | objectProto | functionProto | proto
  | valueOf | toString | symbol | symbolProto
  deriving Repr, DecidableEq, Lean.ToExpr

def Slot.index : Slot → Nat
  | .global => 0
  | .object => 1
  | .big => 2
  | .objectProto => 3
  | .functionProto => 4
  | .proto => 5
  | .valueOf => 6
  | .toString => 7
  | .symbol => 8
  | .symbolProto => 9

def address (r : Origin) (k : Slot) : ObjectId :=
  match r with
  | .current => k.index
  | .foreign => 10 + k.index

theorem distinct (a b : Slot) : address .current a ≠ address .foreign b := by
  have lo : a.index < 10 := by cases a <;> decide
  exact Nat.ne_of_lt (Nat.lt_of_lt_of_le lo (Nat.le_add_right 10 b.index))

def fresh : ObjectId := 20

theorem below (r : Origin) (k : Slot) : address r k < fresh := by
  cases r <;> cases k <;> decide

def key (s : String) := Key.string (Assignments.ascii s)
def tagKey := Key.symbol 0
def tag := Objects.Value.primitive (.text (Assignments.ascii "BigInt"))

def link (r : Origin) (k : Slot) := Descriptor.data (.object (address r k)) true false true

def contents (r : Origin) : Slot → Object
  | .global => {prototype := some (address r .objectProto), properties :=
      [(key "Object",link r .object),(key "BigInt",link r .big),(key "Symbol",link r .symbol)]}
  | .object => {prototype := some (address r .functionProto), properties :=
      [(key "prototype",.data (.object (address r .objectProto)) false false false)]}
  | .big => {prototype := some (address r .functionProto), properties :=
      [(key "prototype",.data (.object (address r .proto)) false false false)]}
  | .objectProto => {}
  | .functionProto => {prototype := some (address r .objectProto)}
  | .proto => {prototype := some (address r .objectProto),properties :=
      [(key "constructor",link r .big),(key "toString",link r .toString),
       (key "valueOf",link r .valueOf),(tagKey,.data tag false false true)]}
  | .valueOf | .toString => {prototype := some (address r .functionProto)}
  | .symbol => {prototype := some (address r .functionProto),properties :=
      [(key "prototype",.data (.object (address r .symbolProto)) false false false),
       (key "toStringTag",.data (.symbol 0) false false false)]}
  | .symbolProto => {prototype := some (address r .objectProto),properties :=
      [(key "constructor",link r .symbol),
       (tagKey,.data (.primitive (.text (Assignments.ascii "Symbol"))) false false true)]}

def block (r : Origin) : List Object :=
  [.global,.object,.big,.objectProto,.functionProto,.proto,.valueOf,.toString,.symbol,.symbolProto].map
    (contents r)

def initial : Heap Unit := ⟨block .current ++ block .foreign,()⟩

theorem stored (r : Origin) (k : Slot) :
    initial.node (address r k) = some (contents r k) := by
  cases r <;> cases k <;> rfl

def Reads (r : Origin) (holder : Slot) (field : String) (value : Objects.Value) : Prop :=
  ∀ call : Calls Unit,
    Get call initial (address r holder) (key field) (.object (address r holder)) 1
      (.normal value,initial)

theorem reads {r : Origin} {holder : Slot} {field : String} {v : Objects.Value}
    {w e c : Bool} (own : (contents r holder).own (key field) = some (.data v w e c)) :
    Reads r holder field v := fun _ => ⟨_,.own (stored r holder) own,.data⟩

def methodSlot : Method → Slot
  | .valueOf => .valueOf
  | .toString => .toString

structure Bound (r : Origin) : Prop where
  arity : Properties.intrinsicArity "BigInt" = some 1
  methods : BigIntMethod.Intrinsics
  object : Reads r .global "Object" (.object (address r .object))
  big : Reads r .global "BigInt" (.object (address r .big))
  proto : Reads r .big "prototype" (.object (address r .proto))
  lookup : ∀ m : Method, Reads r .proto m.key (.object (address r (methodSlot m)))

theorem bound (r : Origin) : Bound r := by
  refine ⟨rfl,BigIntMethod.intrinsics,reads (w:=true) (e:=false) (c:=true) rfl,
    reads (w:=true) (e:=false) (c:=true) rfl,
    reads (w:=false) (e:=false) (c:=false) rfl,?_⟩
  intro m
  cases m <;> exact reads (w:=true) (e:=false) (c:=true) rfl

inductive Family where
  | bigInt | symbol
  deriving Repr, DecidableEq, Lean.ToExpr

def Family.name : Family → String
  | .bigInt => "BigInt"
  | .symbol => "Symbol"

def Family.arity : Family → Nat
  | .bigInt => 1
  | .symbol => 0

def Family.ctor : Family → Slot
  | .bigInt => .big
  | .symbol => .symbol

def Family.proto : Family → Slot
  | .bigInt => .proto
  | .symbol => .symbolProto

structure Linked (r : Origin) (f : Family) : Prop where
  arity : Properties.intrinsicArity f.name = some f.arity
  global : Reads r .global f.name (.object (address r f.ctor))
  target : Reads r f.ctor "prototype" (.object (address r f.proto))
  reverse : Reads r f.proto "constructor" (.object (address r f.ctor))
  symbol : Reads r .global "Symbol" (.object (address r .symbol))
  tag : Reads r .symbol "toStringTag" (.symbol 0)

theorem linked (r : Origin) (f : Family) : Linked r f := by
  cases f <;> exact ⟨rfl,reads (w:=true) (e:=false) (c:=true) rfl,
    reads (w:=false) (e:=false) (c:=false) rfl,
    reads (w:=true) (e:=false) (c:=true) rfl,
    reads (w:=true) (e:=false) (c:=true) rfl,
    reads (w:=false) (e:=false) (c:=false) rfl⟩

end JsProof.Test262.PrimitiveHome
