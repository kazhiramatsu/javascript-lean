import Test262TemporalPartialArgument
import Test262TemporalOffsetTypesLabel

/-!
The diagnostic for a destructured row uses String(value) only
when the second cell is missing. Prefer the stored message even for
symbols and initialized objects. The remaining tables use typeof or
a string operand and a literal template with a single substitution.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPartial
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii guarded unpack)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo Global Clean Part Bag Atom readValue Sample)
open Objects.Temporal.Partial (Getter Property excluded)
open ISO.Bounds (Stamp)
open TemporalRelations (Source Definition Suitable)
variable {S : Type} {w t u : World S} {r : Realm} {f g : Family} {e : TypeErrorInfo}
  {i j : ObjectId} {xs : Bag} {x : V} {strict : Bool}

inductive Style where
  | destructure | typeofLabel | stringLabel | forEach
  deriving DecidableEq, Lean.ToExpr

structure Row where
  arg : Argument
  message : Option Text
  deriving Lean.ToExpr

def rowValues (x : V) : Option Text → List V
  | none => [x]
  | some s => [x,.primitive (.text s)]

def render (r : Realm) (x : V) (m : Option Text) : Style → Option Text
  | .destructure => do
    if let some s := m then return s
    let .primitive d := x | none
    let some (.normal text) := TemporalOffsetTypes.codec.asText (.primitive d) | none
    return text
  | .typeofLabel => do
    let .primitive (.text text) := IntrinsicType.typeOf r.calls x | none
    return ascii "Does not support " ++ text
  | .stringLabel => do
    let .primitive (.text text) := x | none
    return text
  | .forEach => do
    let .primitive (.text text) := x | none
    return ascii "bad argument (" ++ text ++ ascii ")"

def Displayed (r : Realm) (s : Style) (x : V) (m : Option Text) :=
  ∃ text, render r x m s = some text ∧ Text.Representable text

local instance (text : Text) : Decidable (Text.Representable text) := by
  unfold Text.Representable Text.Valid
  infer_instance

def showable (s : Style) (row : Row) :=
  if s = .destructure && row.message.isSome then true else
    match row.arg with
    | .sample (.basic d) =>
      (render (Initial.realm .date) (.primitive d) row.message s).any
        (fun text => decide (Text.Representable text))
    | .sample .fresh => decide (s = .typeofLabel)
    | _ => false

private theorem one {v : Option Text} {p : Text → Bool} (ok : v.any p = true) :
    ∃ t, v = some t ∧ p t = true := by
  cases v with
  | none => cases ok
  | some x => exact ⟨x,rfl,ok⟩

private theorem every {v : Option Text} {p : Text → Bool} (ok : v.all p = true)
    (t : Text) (eq : v = some t) : p t = true := by
  rw [eq] at ok
  exact ok

theorem visible {s : Style} {row : Row} (ok : showable s row = true)
    (bounds : ∀ text, row.message = some text → Text.Representable text)
    (did : Evaluate strict r i w row.arg x t) : Displayed r s x row.message := by
  rcases row with ⟨arg,m⟩
  simp only [showable] at ok
  split at ok
  next h =>
    obtain ⟨first,someLabel⟩ := Bool.and_eq_true_iff.mp h
    have eq : s = .destructure := of_decide_eq_true first
    subst s
    cases m with
    | none => cases someLabel
    | some label => exact ⟨label,rfl,bounds _ rfl⟩
  next =>
    cases arg <;> try cases ok
    case sample v =>
      cases did with
      | scalar made =>
        cases made with
        | basic =>
          rename_i d _
          obtain ⟨text,value,fits⟩ := one ok
          refine ⟨text,?_,of_decide_eq_true fits⟩
          cases d <;> cases s <;> exact value
        | fresh =>
          have eq : s = .typeofLabel := of_decide_eq_true ok
          subst s
          exact ⟨_,rfl,by decide⟩

def good (f : Family) (s : Style) (row : Row) :=
  row.arg.bad f && showable s row &&
    row.message.all (fun text => decide (Text.Representable text))

theorem prepare {s : Style} {row : Row} (strict : Bool) (h : Home r e f w) (obj : Ready r w f i)
    (ok : good f s row = true) :
    ∃ x t, Evaluate strict r i w row.arg x t ∧ w.extendsHeap t ∧ Evidence r f t x ∧
      Displayed r s x row.message := by
  rw [good,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨x,t,did,ev,ext⟩ := evaluate strict h obj ok.1.1
  exact ⟨x,t,did,ext,ev,visible ok.1.2 (fun text ht => of_decide_eq_true (every ok.2 text ht)) did⟩

structure Table where
  name : String
  style : Style
  rows : List Row
  deriving Lean.ToExpr

def Table.ok (f : Family) (a : Table) :=
  !a.rows.isEmpty && decide (a.rows.length ≤ Arrays.maxLength) &&
    a.rows.all (good f a.style)

end JsProof.Test262.TemporalPartial
