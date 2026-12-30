import Test262DateBirth
import Test262DateFieldsCalendar
import NumberOrder

/-! In a UTC host, one decomposition justifies any ordered list of
UTC and local clock getters, including the exact sign of zero.
Ordinary lookup and the Date receiver guard are checked for each call. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.DateMidnight
open Objects Dates
open Values (Number)
open GeneratorMeta (key V)
open DateStatic.Example (world table)
open DateSetter (Birth)
open DateFields (result)

structure Reading where
  utc : Bool
  field : Field
  expected : Number
  deriving Lean.ToExpr

def Reading.actual (r : Reading) (ms : Int) (p : Parts) := Epoch.finite (p.field ms r.field)

def accepts (ms : Int) (p : Parts) : List Reading → Bool
  | [] => true
  | r :: rs => (result (r.actual ms p)).sameValue r.expected && accepts ms p rs

structure Returned (w : World Unit) (i : ObjectId) (ms : Int) (m : Method) (v : Epoch) : Prop where
  method : DateTable.Invoked table m w i
  body : enter w (.object i) [] (getter m) = some (.normal v,w)
  projection : ReadUTC m (.finite ms) v

inductive Observed (w : World Unit) (i : ObjectId) (ms : Int) (p : Parts) :
    List Reading → Prop where
  | stop : Observed w i ms p []
  | next : Returned w i ms (.get r.utc r.field) (r.actual ms p) →
      (result (r.actual ms p)).sameValue r.expected = true →
      Observed w i ms p rs → Observed w i ms p (r::rs)

variable {w : World Unit} {i : ObjectId} {ms : Int} {p : Parts} {rs : List Reading}

theorem observed (ready : DateStatic.Ready table 43 w)
    (obj : DateRealm.Holds table.realm w i (.finite ms))
    (split : decompose ms = some p) (h : accepts ms p rs = true) : Observed w i ms p rs := by
  induction rs with
  | nil => exact .stop
  | cons r rs ih =>
    rw [accepts,Bool.and_eq_true] at h
    have projected : readUTC (.get r.utc r.field) (.finite ms) = some (r.actual ms p) := by
      rw [readUTC,split]
      rfl
    obtain ⟨call,exactField⟩ := same_heap obj.slot projected
    exact .next ⟨DateTable.invoked ready.table rfl obj.node,call,exactField⟩ h.1 (ih h.2)

theorem zero_sign (r : Reading) (zero : p.field ms r.field = 0) :
    result (r.actual ms p) = .posZero ∧
    (result (r.actual ms p)).sameValue .negZero = false ∧
    (result (r.actual ms p)).sameValue .posZero = true := by
  rw [Reading.actual,zero]
  exact ⟨rfl,rfl,rfl⟩

structure Group where
  birth : Birth
  negative : Bool
  fields : List Reading
  deriving Lean.ToExpr

def run (g : Group) : Option Int := do
  let .finite ms ← g.birth.eval | none
  guard (decide (ms < 0) = g.negative)
  let p ← decompose ms
  guard (accepts ms p g.fields)
  return ms

structure Reads (g : Group) (w : World Unit) (i : ObjectId) (ms : Int) : Prop where
  receiver : DateRealm.Holds table.realm w i (.finite ms)
  time : Returned w i ms .getTime (.finite ms)
  comparison : (result (.finite ms)).lt .posZero = g.negative
  fields : ∃ p, decompose ms = some p ∧ Observed w i ms p g.fields

theorem safe (h : (Epoch.finite ms).Valid) : ms.natAbs ≤ 2^53 := by
  have bounds : -limit ≤ ms ∧ ms ≤ limit := h
  apply Nat.le_trans _ (show 8640000000000000 ≤ 2^53 by decide)
  cases ms with
  | ofNat _ => exact Int.ofNat_le.mp bounds.2
  | negSucc _ => exact Int.ofNat_le.mp (Int.le_of_neg_le_neg bounds.1)

theorem visit (start : DateStatic.Ready table 43 w) {g : Group} (ok : run g = some ms) :
    ∃ i t, DateSetter.New table 43 w g.birth i (.finite ms) t ∧ DateStatic.Ready table 43 t ∧
      Reads g t i ms := by
  unfold run at ok
  cases src : g.birth.eval with
  | none => rw [src] at ok; cases ok
  | some e =>
    rw [src] at ok
    cases e with
    | invalid => cases ok
    | finite n =>
      change (do
        guard (decide (n < 0) = g.negative)
        let p ← decompose n
        guard (accepts n p g.fields)
        pure n) = some ms at ok
      by_cases neg : decide (n < 0) = g.negative
      · rw [guard,ite_eq_left neg] at ok
        change (do
          let p ← decompose n
          guard (accepts n p g.fields)
          pure n) = some ms at ok
        obtain ⟨p,split,rest⟩ := Assign.bind_some_iff.mp ok
        cases keep : accepts n p g.fields with
        | false => rw [keep] at rest; cases rest
        | true =>
          rw [keep] at rest
          cases rest
          obtain ⟨j,t,created,live⟩ := DateSetter.fresh start src
          have obj := created.allocate.holds
          obtain ⟨call,projection⟩ := same_heap (m:=.getTime) (out:=.finite ms) obj.slot rfl
          exact ⟨j,t,created,live,obj,⟨DateTable.invoked live.table rfl obj.node,call,projection⟩,
            (Number.int_lt (safe obj.valid) (j:=0) (by decide)).trans neg,
            p,split,observed live obj split keep⟩
      · rw [guard,ite_eq_right neg] at ok
        cases ok

end JsProof.Test262.DateMidnight
