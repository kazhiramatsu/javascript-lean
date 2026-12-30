import ObjectRegExpFlagsAccess
import ObjectRegExpToString
import Test262StringCoercion
import Test262IntrinsicOwnMaterialize
import Test262IntrinsicTypeRules
import ObjectHasInstance

/-! Two disjoint sets of ordinary intrinsic objects. Slots 0 through 30
are local to a realm, while well-known symbol identities are shared.
Only the RegExp prototype surface is intended for full key enumeration.
Other nodes are projections onto properties used by the programs. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpPrototypeForeign
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open PrimitiveHome (key)
open RegExpFlags (Flag)
open RegExpDisplay (Render)
open IntrinsicOwn (Reads)

inductive Side where
  | home | guest
  deriving Repr, Lean.ToExpr, DecidableEq

def Side.base : Side → Nat
  | .home => 0
  | .guest => 31

def Side.atId (r : Side) (n : Nat) := r.base + n
def Side.proto (r : Side) := r.atId 4
def Side.rx (r : Side) := Value.object r.proto

inductive Field where
  | flag (f : Flag)
  | source
  deriving Repr, Lean.ToExpr, DecidableEq

def Field.key : Field → Key
  | .flag f => f.key
  | .source => RegExpConstructor.sourceKey

def Field.getter (r : Side) : Field → ObjectId
  | .source => r.atId 8
  | .flag f => r.atId (9 + f.ctorIdx)

def method (r : Side) (offset : Nat) : Descriptor :=
  .data (.object (r.atId offset)) true false true

def protoLink (r : Side) (offset : Nat) : Descriptor :=
  .data (.object (r.atId offset)) false false false

def surface (r : Side) : Object :=
  let sym := fun (c : Symbols.Constant) => Key.symbol c.id
  let ordinary := [
    (key "constructor",method r 3),(key "compile",method r 22),
    (key "exec",method r 23),(key "test",method r 24),
    (key "toString",method r 17),(Strings.Protocol.flags,RegExpDisplay.descriptor (r.atId 7)),
    (RegExpConstructor.sourceKey,RegExpDisplay.descriptor (r.atId 8))]
  let flags := RegExpFlags.order.map fun f =>
    (f.key,RegExpDisplay.descriptor (Field.getter r (.flag f)))
  let special := [(sym .matching,method r 25),(sym .matchAll,method r 26),
    (sym .replace,method r 27),(sym .search,method r 28),(sym .split,method r 29)]
  ⟨some (r.atId 0),true,ordinary ++ flags ++ special⟩

def nodes (r : Side) : List Object :=
  let fn := fun props => Object.mk (some (r.atId 1)) true props
  let plain := fun base props => Object.mk (some (r.atId base)) true props
  [{},plain 0 [(key "call",method r 2)],fn [],
    fn [(key "prototype",protoLink r 4)], surface r,
    plain 30 [(key "prototype",protoLink r 6)],plain 21 [(key "constructor",method r 5)]] ++
  List.replicate 11 (fn []) ++
  [plain 0 [(key "RegExp",method r 3),(key "TypeError",method r 5),(key "Object",method r 19)],
   fn [(key "prototype",protoLink r 0),(key "getOwnPropertyDescriptor",method r 20)],
   fn [],plain 0 [(key "constructor",method r 30)]] ++
  List.replicate 8 (fn []) ++ [fn [(key "prototype",protoLink r 21)]]

def start : World := ⟨nodes .home ++ nodes .guest,{}⟩

def callable (i : ObjectId) : Bool :=
  decide (i < 62) && ![0,4,6,18,21].contains (i % 31)

theorem separate (i j : Nat) (small : i < 31) :
    Side.home.atId i ≠ Side.guest.atId j := by
  change 0 + i ≠ 31 + j
  rw [Nat.zero_add]
  exact Nat.ne_of_lt (Nat.lt_of_lt_of_le small (Nat.le_add_right 31 j))

theorem prototype (r : Side) :
    start.node r.proto = some (surface r) ∧ callable r.proto = false := by
  cases r <;> exact ⟨rfl,rfl⟩

theorem role (r : Side) (field : Field) :
    (surface r).own field.key = some (RegExpDisplay.descriptor (field.getter r)) ∧
    callable (field.getter r) = true ∧
    start.node (field.getter r) = some ⟨some (r.atId 1),true,[]⟩ := by
  cases field with
  | source => cases r <;> exact ⟨rfl,rfl,rfl⟩
  | flag f => cases r <;> cases f <;> exact ⟨rfl,rfl,rfl⟩

structure Published (r : Side) : Prop where
  rx : Reads start (r.atId 18) (key "RegExp") (.object (r.atId 3))
  receiver : Reads start (r.atId 3) (key "prototype") r.rx
  ctor : Reads start (r.atId 18) (key "TypeError") (.object (r.atId 5))
  api : Reads start (r.atId 18) (key "Object") (.object (r.atId 19))
  descriptor : Reads start (r.atId 19) (key "getOwnPropertyDescriptor") (.object (r.atId 20))
  methodCall : Reads start (r.atId 1) (key "call") (.object (r.atId 2))
  display : Reads start r.proto (key "toString") (.object (r.atId 17))

theorem published (r : Side) : Published r := by
  cases r <;> constructor <;> intro call <;> exact get_iff.mpr rfl

end JsProof.Test262.RegExpPrototypeForeign
