import ObjectArraySearch
import Test262Array
import Test262LexFacts

/-! Restricted Script grammar for array searches. Offset, needle and
receiver remain separate expressions. Ordinary data properties are limited
to decimal keys and length, so no assignment can shadow a method name.
The closed intrinsic names are disjoint from all local bindings. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SearchScripts
open Objects Values ArraySearch

def lexAll (body : String) : Result Lex.Tokens := do
  let (masked,slots) ← Lex.prepare body
  let tokens ← Assignments.lexAll masked
  Lex.restore slots tokens

theorem lex_stages {body : String} {masked : String × List Lex.Slot}
    {plain : Source.Tokens} {ts : Lex.Tokens}
    (mask : Lex.prepare body = .ok masked)
    (scan : Assignments.lexAll masked.1 = .ok plain)
    (restored : Lex.restore masked.2 plain = .ok ts) : lexAll body = .ok ts := by
  obtain ⟨input, slots⟩ := masked
  unfold lexAll
  rw [mask]
  change (Assignments.lexAll input >>= fun tokens => Lex.restore slots tokens) = _
  change Assignments.lexAll input = _ at scan
  rw [scan]
  exact restored

theorem exact_slots {body : String} {ts : Lex.Tokens} (ok : lexAll body = .ok ts) :
    ∃ masked slots input, Lex.prepare body = .ok (masked,slots) ∧
      Assignments.lexAll masked = .ok input ∧ Lex.Restored slots input ts ∧
      ts.filterMap Lex.entry = slots := by
  unfold lexAll at ok
  cases h : Lex.prepare body with
  | error => rw [h] at ok; cases ok
  | ok pair =>
    obtain ⟨masked,slots⟩ := pair
    rw [h] at ok
    change (Assignments.lexAll masked >>= fun input => Lex.restore slots input) = _ at ok
    cases h' : Assignments.lexAll masked with
    | error => rw [h'] at ok; cases ok
    | ok ts' =>
      rw [h'] at ok
      have back : Lex.Restored slots ts' ts := Lex.restore_sound ok
      exact ⟨masked,slots,ts',rfl,h',back,back.entries⟩

inductive Scalar where
  | constant (p : ArrayScripts.Constant)
  | decimal (negative : Bool) (coefficient : Nat) (exponent : Int)
  | big (z : Int)
  deriving Lean.ToExpr, Repr

def Scalar.eval : Scalar → Option Datum
  | .constant p => some p.value
  | .decimal neg c e => (Decimal.ofParts neg c e).map Datum.number
  | .big z => some (.big z)

theorem decimal_iff (neg : Bool) (c : Nat) (e : Int) (x : Number) :
    (Scalar.decimal neg c e).eval = some (.number x) ↔ c < 10^20 ∧ e.natAbs ≤ 4096 ∧
      Decimal.Rounded neg (Decimal.parts c e).1 (Decimal.parts c e).2 x := by
  rw [← Decimal.ofParts_iff]
  constructor
  · intro evaluated
    obtain ⟨n,ok,eq⟩ := Assign.map_some evaluated
    cases eq
    exact ok
  · intro ok
    rw [Scalar.eval,ok]
    rfl

inductive Intrinsic where
  | objectProto | arrayProto | booleanProto | numberProto | stringProto | math | json
  deriving Lean.ToExpr, Repr

inductive Term where
  | scalar (s : Scalar)
  | name (id : String)
  | builtin (b : Intrinsic)
  | box (s : Scalar)
  | symbol (description : Option Text)
  | emptyObject | emptyArray
  deriving Lean.ToExpr, Repr

inductive Property where
  | key (k : Key)
  | variableIndex (name : String)
  deriving Lean.ToExpr, Repr

inductive Input where
  | basic (a : Term)
  | array (slots : List (Option Term))
  | construct (viaNew : Bool) (args : List Term)
  | record (fields : List (Key × Term))
  | read (base : Term) (property : Property)
  deriving Lean.ToExpr, Repr

structure Call where
  method : Method
  holder : Input
  explicit : Option Input
  args : List Input
  deriving Lean.ToExpr, Repr

inductive Expr where
  | input (v : Input)
  | search (c : Call)
  deriving Lean.ToExpr, Repr

inductive Statement where
  | bind (fresh : Bool) (name : String) (expr : Expr)
  | uninitialized (name : String)
  | write (receiver : Term) (property : Property) (value : Expr)
  | same (negate : Bool) (left right : Expr)
  | throws (c : Call)
  deriving Lean.ToExpr, Repr

def localName (name : String) : Bool :=
  ["obj","arr","targetObj","a","a1","a2","fromIndex","i","child","sample","func","obj1",
    "obj2","obj3","f","objOne","objTwo","objThree","str","arrProtoLen","_false","_NaN",
    "one","_float","szFalse","_undefined1","_undefined2","_null","b","el","elIndex",
    "arrayLike","res","o","calls","stopped","symbol","array","x","y","value","result",
    "accessed","toStringAccessed","valueOfAccessed"].contains name

def protectedKey (s : Text) : Bool :=
  (s == Assignments.ascii "length") || (!s.isEmpty && s.all fun u => decide (48 ≤ u ∧ u ≤ 57))

end JsProof.Test262.SearchScripts
