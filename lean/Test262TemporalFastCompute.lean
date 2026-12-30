import Test262TemporalFastHelper

/-!
Compare converted coordinates, carry the selected default difference unit,
and prove that the requested total in nanoseconds is an exactly represented
Number. A year, month or week contribution requires more context.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFast
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Fast
open TemporalInvalid (Site Realm Live Ready)
open TemporalText (Expect)
open GeneratorMeta (key V ascii)

def unit : Family → Options.Measure
  | .instant => .second
  | _ => .day

def compute (op : TemporalInvalid.Op) (first : Bool) (x : Payload) (base : Option Payload) :
    Option ISO.Result :=
  match op,base with
  | .fromString,none => some (.value ⟨x,.utc⟩)
  | .compare,some y => do
    let a ← ISO.Bounds.metric x
    let b ← ISO.Bounds.metric y
    return .comparison (ISO.Bounds.signum (if first then a-b else b-a))
  | .equals,some y => some (.equality (decide (y = x)))
  | .since,some y | .until,some y => do
    let d ← Exact.compute (op == .since) (unit x.family) y x
    return .value ⟨.duration d,.utc⟩
  | _,_ => none

inductive Computed (first : Bool) (x : Payload) : TemporalInvalid.Op → Option Payload → ISO.Result → Prop where
  | fromValue : Computed first x .fromString none (.value ⟨x,.utc⟩)
  | cmp : ISO.Bounds.metric x = some a → ISO.Bounds.metric y = some b →
      Computed first x .compare (some y)
        (.comparison (ISO.Bounds.signum (if first then a-b else b-a)))
  | same : (v = true ↔ y = x) → Computed first x .equals (some y) (.equality v)
  | elapsed : (op = .since ∨ op = .until) →
      Exact.Result (op == .since) (unit x.family) y x d →
      Computed first x op (some y) (.value ⟨.duration d,.utc⟩)

theorem computed {first x y op v} (hit : compute op first x y = some v) :
    Computed first x op y v := by
  unfold compute at hit
  split at hit
  · cases hit; exact .fromValue
  · obtain ⟨_,left,hit⟩ := Exact.next hit
    obtain ⟨_,right,hit⟩ := Exact.next hit
    cases hit
    exact .cmp left right
  · cases hit; exact .same decide_eq_true_iff
  · obtain ⟨_,h,hit⟩ := Exact.next hit
    cases hit
    exact .elapsed (.inl rfl) (Exact.computed h)
  · obtain ⟨_,h,hit⟩ := Exact.next hit
    cases hit
    exact .elapsed (.inr rfl) (Exact.computed h)
  · cases hit

inductive Assertion where
  | standard (expected : Expect) (calendar : Option Text)
  | total (n : Int)
  deriving Lean.ToExpr, Repr

def accepts (a : ISO.Result) : Assertion → Bool
  | .standard e cal =>
    TemporalText.matchesAnswer none e a &&
    match cal with
    | none => true
    | some id =>
      match a with
      | .value ⟨.dateTime ..,_⟩ => decide (id = ISO.isoId)
      | _ => false
  | .total n =>
    match a with
    | .value ⟨.duration d,_⟩ =>
      decide (d.years = 0 ∧ d.months = 0 ∧ d.weeks = 0 ∧ n = d.normalized ∧ n.natAbs ≤ 2^53)
    | _ => false

theorem total {n : Int} {d : Duration}
    (hit : accepts (.value ⟨.duration d,.utc⟩) (.total n) = true) :
    d.years = 0 ∧ d.months = 0 ∧ d.weeks = 0 ∧ n = d.normalized ∧
    (Number.ofInt d.normalized).finiteUnits = some (decide (n < 0),n.natAbs*2^1074) := by
  change decide (_ ∧ _ ∧ _ ∧ _ ∧ _) = true at hit
  obtain ⟨y,m,w,h,safe⟩ := of_decide_eq_true hit
  rw [h] at safe ⊢
  exact ⟨y,m,w,rfl,Number.int_exact safe⟩

end JsProof.Test262.TemporalFast
