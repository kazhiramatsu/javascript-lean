import ObjectRules

/-! Stage 3 legacy RegExp static accessors, proposal revision
e4257f8e83c4d4b648ef1b6150c01ba5938def37. This optional extension has
nineteen property names but fourteen logical slots. Aliases share
the corresponding slot. Only the two input keys have setters. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpLegacyAccess
open Values (Text)

inductive Digit where
  | one | two | three | four | five | six | seven | eight | nine
  deriving DecidableEq, Repr, Lean.ToExpr

def Digit.number : Digit → Nat
  | .one => 1 | .two => 2 | .three => 3 | .four => 4 | .five => 5
  | .six => 6 | .seven => 7 | .eight => 8 | .nine => 9

theorem Digit.range (d : Digit) : 1 ≤ d.number ∧ d.number ≤ 9 := by cases d <;> decide

inductive Field where
  | input | lastMatch | lastParen | left | right
  deriving DecidableEq, Repr, Lean.ToExpr

inductive Slot where
  | field (f : Field)
  | capture (d : Digit)
  deriving DecidableEq, Repr, Lean.ToExpr

inductive Name where
  | field (f : Field) (short : Bool)
  | capture (d : Digit)
  deriving DecidableEq, Repr, Lean.ToExpr

def digits : List Digit := [.one,.two,.three,.four,.five,.six,.seven,.eight,.nine]
def fields : List Field := [.input,.lastMatch,.lastParen,.left,.right]

def table : List Name :=
  digits.map Name.capture ++ fields.flatMap (fun f => [.field f false,.field f true])

def Field.full : Field → String
  | .input => "input" | .lastMatch => "lastMatch" | .lastParen => "lastParen"
  | .left => "leftContext" | .right => "rightContext"

def Field.brief : Field → String
  | .input => "$_" | .lastMatch => "$&" | .lastParen => "$+"
  | .left => "$`" | .right => "$'"

def Name.slot : Name → Slot
  | .field f _ => .field f
  | .capture d => .capture d

def Name.units : Name → Text
  | .field f b => (bytes (if b then f.brief else f.full)).map Char.toNat
  | .capture d => [36,48+d.number]

def Name.key (n : Name) := Key.string n.units

def resolve (u : Text) := table.find? (fun n => decide (n.units = u))

theorem resolves (n : Name) : resolve n.units = some n := by
  cases n with
  | field f short => cases f <;> cases short <;> rfl
  | capture d => cases d <;> rfl

theorem injective {a b : Name} (eq : a.units = b.units) : a = (b : Name) := by
  have hit := resolves a
  rw [eq,resolves] at hit
  exact (Option.some.inj hit).symm

def Name.rank : Name → Nat
  | .capture d => d.number-1
  | .field f b =>
    let i := match f with
      | .input => 0 | .lastMatch => 1 | .lastParen => 2 | .left => 3 | .right => 4
    9 + 2*i + (if b then 1 else 0)

def Name.getter (n : Name) : ObjectId := 16+n.rank

def setterId (short : Bool) : ObjectId := if short then 36 else 35

def Name.setter : Name → Option ObjectId
  | .field .input short => some (setterId short)
  | _ => none

def Name.descriptor (n : Name) :=
  Descriptor.accessor (some n.getter) n.setter false true

def constructor (parent : Option ObjectId) : Object :=
  ⟨parent,true,table.map (fun n => (n.key,n.descriptor))⟩

theorem owns (parent : Option ObjectId) (n : Name) :
    (constructor parent).own n.key = some n.descriptor := by
  cases n with
  | field f short => cases f <;> cases short <;> rfl
  | capture d => cases d <;> rfl

theorem attributes (n : Name) :
    n.descriptor.enumerable = false ∧ n.descriptor.configurable = true := ⟨rfl,rfl⟩

inductive Action where
  | getter (n : Name)
  | setter (short : Bool)
  deriving DecidableEq, Repr, Lean.ToExpr

def dispatch (id : ObjectId) : Option Action :=
  if id = setterId false then some (.setter false)
  else if id = setterId true then some (.setter true)
  else (table.find? (fun n => decide (id = n.getter))).map Action.getter

theorem dispatched (n : Name) : dispatch n.getter = some (.getter n) := by
  cases n with
  | field f short => cases f <;> cases short <;> rfl
  | capture d => cases d <;> rfl

theorem assigned (b : Bool) : dispatch (setterId b) = some (.setter b) := by
  cases b <;> rfl

end JsProof.Objects.RegExpLegacyAccess
