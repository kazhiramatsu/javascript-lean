import ObjectTemporalRelationsCompare
import Test262TemporalRoundGuard
import Test262TemporalDayScope

/-!
One Script can compare initialized bindings, freshly constructed
operands and ISO strings. Keep the receiver of equals distinct from
its converted argument. A bare string cannot serve as that receiver.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelations
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii guarded unpack)
open TemporalInvalid (Realm Site Live Ready)
open ISO.Bounds (Stamp zoneNS)
open ZoneString (Zone)
open Relations (fields order zone same)
open TemporalStringSeries (Memory Ext)
open TopLevel (Goal Cell Env)

inductive Mode where
  | compare | equal
  deriving DecidableEq, Lean.ToExpr, Repr

structure Signature where
  family : Family
  mode : Mode
  deriving DecidableEq, Lean.ToExpr, Repr

def Signature.site (s : Signature) : Site :=
  ⟨s.family,if s.mode = .compare then .compare else .equals⟩

inductive Source where
  | ctor (xs : List Literal)
  | fromText (text : Text)
  deriving Lean.ToExpr, Repr

def zoned : List Literal → Option Stamp
  | .big ns :: .text raw :: tail => do
    guard (TemporalConstruct.iso tail.head? ∧ validInstant ns = true)
    let z ← ISO.Bounds.zoneKey raw
    return ⟨.zonedUTC ns,z,none⟩
  | _ => none

def readString (f : Family) (value : Text) : Option Stamp := do
  guard (f ≠ .zonedDateTime)
  let d ← ISO.convert f value
  return ⟨d.payload,none,none⟩

def Source.read (f : Family) : Source → Option Stamp
  | .ctor xs => if f = .zonedDateTime then zoned xs else
      (Input.mk f xs).evaluate.map (fun p => ⟨p,none,none⟩)
  | .fromText value => readString f value

structure Definition where
  name : String
  init : Source
  deriving Lean.ToExpr, Repr

def names (ds : List Definition) := ds.map (fun d => key d.name)

def lookup (f : Family) (x : String) : List Definition → Option Stamp
  | [] => none
  | d :: ds => if key d.name = key x then d.init.read f else lookup f x ds

inductive Operand where
  | name (id : String)
  | fresh (src : Source)
  | string (value : Text)
  deriving Lean.ToExpr, Repr

def Operand.read (f : Family) (ds : List Definition) : Operand → Option Stamp
  | .name id => lookup f id ds
  | .fresh src => src.read f
  | .string raw => readString f raw

inductive Expected where
  | sign (n : Int)
  | flag (value : Bool)
  deriving Lean.ToExpr, Repr

structure Query where
  first : Operand
  second : Operand
  expect : Expected
  deriving Lean.ToExpr, Repr

def Expected.accepts (a b : Stamp) (n : Int) : Mode → Expected → Bool
  | .compare,.sign k => decide (n = k)
  | .equal,.flag v => decide (same a b n = v)
  | _,_ => false

def Operand.object : Operand → Bool
  | .string _ => false
  | _ => true

def Query.valid (s : Signature) (ds : List Definition) (q : Query) :=
  (decide (s.mode = .compare) || q.first.object) &&
    (q.first.read s.family ds).any (fun a => (q.second.read s.family ds).any (fun b =>
      (order a b).any (fun n => q.expect.accepts a b n s.mode)))

structure Program where
  sig : Signature
  mutableNames : Bool
  definitions : List Definition
  tests : List Query
  deriving Lean.ToExpr, Repr

def check (p : Program) :=
  p.sig.site.target.admitted && decide (p.sig.family ≠ .duration) &&
    TemporalDay.unique (names p.definitions) &&
    p.definitions.all (fun d => (d.init.read p.sig.family).isSome) &&
    !p.tests.isEmpty && p.tests.all (Query.valid p.sig p.definitions)

end JsProof.Test262.TemporalRelations
