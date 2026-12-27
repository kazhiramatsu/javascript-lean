import Test262SymbolMethod
import ObjectDefineProperty

/-! Wrapper conversion with mutable method providers. A Script has one
primitive family. Every Object(value) allocates a new wrapper. An
anonymous Symbol gets a fresh identity above all well-known symbols.
Method providers can change while their accessor closures stay installed. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Wrappers
open Objects
open Values (Datum Text)
open PrimitiveHome (address)

inductive Family where
  | bigint | symbol
  deriving Repr, Lean.ToExpr, DecidableEq

def Family.proto : Family → ObjectId
  | .bigint => address .current .proto
  | .symbol => SymbolPrototype.protoId

inductive Subject where
  | bigint (z : Int)
  | fresh (description : Option Text)
  | constant (c : Symbols.Constant)
  deriving Repr, Lean.ToExpr

def Subject.family : Subject → Family
  | .bigint _ => .bigint
  | _ => .symbol

def Subject.value (i : ObjectId) : Subject → Objects.Value
  | .bigint z => .primitive (.big z)
  | .fresh _ => .symbol (Symbols.firstFree + i)
  | .constant c => .symbol c.id

def Subject.text : Subject → Text
  | .bigint z => BigIntRadix.render 10 z
  | .fresh d => SymbolPrototype.descriptive d
  | .constant c => SymbolPrototype.descriptive (some c.description)

theorem fresh_not_well_known (i : ObjectId) (d : Option Text) (c : Symbols.Constant) :
    Subject.value i (.fresh d) ≠ Subject.value i (.constant c) := by
  intro same
  exact Nat.not_lt_of_ge (Nat.le_add_right Symbols.firstFree i)
    ((Objects.Value.symbol.inj same).symm ▸ Symbols.below c)

theorem fresh_distinct (d e : Option Text) (different : i ≠ j) :
    Subject.value i (.fresh d) ≠ Subject.value j (.fresh e) :=
  fun same => different (Nat.add_left_cancel (Objects.Value.symbol.inj same))

inductive Field where
  | valueOf | toString
  deriving Repr, Lean.ToExpr, DecidableEq

def Field.key : Field → Key
  | .valueOf => Conversion.valueOfKey
  | .toString => Conversion.toStringKey

def Field.original : Field → Family → ObjectId
  | .valueOf,.bigint => address .current .valueOf
  | .toString,.bigint => address .current .toString
  | .valueOf,.symbol => SymbolPrototype.Member.valueOf.id
  | .toString,.symbol => SymbolPrototype.Member.toString.id

def Field.getter : Field → ObjectId
  | .valueOf => 28
  | .toString => 29

def Field.fn : Field → ObjectId
  | .valueOf => 30
  | .toString => 31

def Field.thrower : Field → ObjectId
  | .valueOf => 32
  | .toString => 33

def failureId : ObjectId := 34

inductive Body where
  | value (d : Datum)
  | append (suffix : Text)
  | scale (factor : Int)
  | fail
  | null
  | undef
  deriving Repr, Lean.ToExpr

def Body.returned (f : Field) : Body → Objects.Value
  | .null => .primitive .null
  | .undef => .undef
  | .fail => .object f.thrower
  | _ => .object f.fn

inductive Counter where
  | gets (f : Field)
  | calls (f : Field)
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Effect where
  | read (k : Key)
  | invoked (id : ObjectId)
  | increment (counter : Counter)
  deriving Repr, Lean.ToExpr, DecidableEq

def count (metric : Counter) : List Effect → Nat
  | [] => 0
  | .increment k :: xs => (if k = metric then 1 else 0) + count metric xs
  | _ :: xs => count metric xs

theorem count_le (metric : Counter) (xs : List Effect) : count metric xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x _ ih =>
    cases x with
    | increment k =>
      rw [count,List.length_cons]
      split
      · rw [Nat.add_comm];exact Nat.succ_le_succ ih
      · rw [Nat.zero_add];exact Nat.le.step ih
    | _ => exact Nat.le.step ih

structure Store where
  valueOf : Body := .undef
  toString : Body := .undef
  active : Option (ObjectId × Subject) := none
  log : List Effect := []

abbrev World := Heap Store

def blankFn : Object := {prototype := some (address .current .functionProto)}
def initial : World :=
  ⟨SymbolPrototype.initial.nodes ++ [blankFn,blankFn,blankFn,blankFn,blankFn,blankFn,{}],{}⟩

def provider (h : World) : Field → Body
  | .valueOf => h.extra.valueOf
  | .toString => h.extra.toString

def replace (h : World) (f : Field) (body : Body) : World :=
  let store := match f with
    | .valueOf => {h.extra with valueOf := body}
    | .toString => {h.extra with toString := body}
  {h with extra := store}

def record (h : World) (event : Effect) : World :=
  {h with extra := {h.extra with log := event :: h.extra.log}}

theorem updated (h : World) (f : Field) (body : Body) :
    provider (replace h f body) f = body ∧ (replace h f body).nodes = h.nodes ∧
    (replace h f body).extra.log = h.extra.log := by cases f <;> exact ⟨rfl,rfl,rfl⟩

theorem retained (h : World) (event : Effect) (f : Field) :
    provider (record h event) f = provider h f ∧ (record h event).nodes = h.nodes :=
  by cases f <;> exact ⟨rfl,rfl⟩

theorem original_own (owner : Family) (f : Field) :
    ∃ o, initial.node owner.proto = some o ∧
      o.own f.key = some (.data (.object (f.original owner)) true false true) := by
  cases owner with
  | bigint =>
    refine ⟨PrimitiveHome.contents .current .proto,rfl,?_⟩
    cases f <;> rfl
  | symbol =>
    refine ⟨SymbolPrototype.prototype,rfl,?_⟩
    cases f <;> rfl

end JsProof.Test262.Wrappers
