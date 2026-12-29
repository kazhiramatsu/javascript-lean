import Test262PrototypeChange
import ObjectIteratorIndexedData

/-! The optional realm of §20.1.3.8. The intrinsic descriptor and
function metadata are installed before reading any expected value.
Snapshot fields refer to the original functions. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PrototypeAttributes
open Objects
open DescriptorScripts (Store V root)
open Values (Text Datum)
open Iteration.Indexed (read)
open Assignments (ascii)

inductive Check where
  | value (expected : Datum)
  | kind (write : Bool) (expected : Text)
  deriving Repr, Lean.ToExpr

inductive Target where
  | accessor
  | method (write length : Bool)
  deriving Repr, Lean.ToExpr

structure Code where
  checks : List Check
  target : Target
  fields : DescriptorScripts.Expr
  deriving Repr, Lean.ToExpr

def Target.key : Target → Key
  | .accessor => Prototypes.legacyKey
  | .method _ false => BoundProperties.nameKey
  | .method _ true => BoundProperties.lengthKey

def Target.select (h : Store) (desc : ObjectId) : Target → Option ObjectId
  | .accessor => some root
  | .method write _ => do
    let .object i ← PrototypeChange.project h desc write | none
    guard (decide (i = PrototypeChange.method write))
    return i

def origin := PrototypeChange.start true

theorem installed (write : Bool) :
    origin.node (PrototypeChange.method write) = some (PrototypeChange.intrinsic write) ∧
    (PrototypeChange.intrinsic write).own BoundProperties.nameKey =
      some (BoundProperties.name
        (ascii (if write then "set " else "get ") ++ ascii "__proto__")) ∧
    (PrototypeChange.intrinsic write).own BoundProperties.lengthKey =
      some (BoundProperties.length (if write then 1 else 0)) := by
  cases write <;> exact ⟨rfl,rfl,rfl⟩

def row (h : Store) (i : ObjectId) : Check → Bool
  | .value expected =>
    (read h i (.string (ascii "value"))).any (Test262.Properties.same (.primitive expected))
  | .kind write expected =>
    decide ((PrototypeChange.project h i write).bind PrototypeChange.intrinsicName = some expected)

def Observed (h : Store) (i : ObjectId) : Check → Prop
  | .value expected => ∃ v, Get PrototypeChange.invoke h i (.string (ascii "value"))
      (.object i) h.nodes.length (.normal v,h) ∧
      Test262.Properties.same (.primitive expected) v = true
  | .kind write expected =>
    (PrototypeChange.project h i write).bind PrototypeChange.intrinsicName = some expected

theorem observed (ok : row h i cmd = true) : Observed h i cmd := by
  cases cmd with
  | kind => rw [Observed];exact of_decide_eq_true ok
  | value expected =>
    rw [row] at ok
    cases ran : read h i (.string (ascii "value")) with
    | none => rw [ran] at ok;cases ok
    | some v =>
      rw [ran] at ok
      exact ⟨v,Iteration.Indexed.get_data ran _,ok⟩

theorem observations {checks : List Check} (ok : checks.all (row h i) = true)
    (member : cmd ∈ checks) : Observed h i cmd := by
  induction checks with
  | nil => cases member
  | cons first more ih =>
    rw [List.all_cons] at ok
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases member with
    | head => exact observed head
    | tail _ has => exact ih tail has

end JsProof.Test262.PrototypeAttributes
