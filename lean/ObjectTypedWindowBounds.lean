import ObjectTypedWindowPrepare

/-!
The window captured by argument conversion is inside the original
element interval. When the end is absent, tracking views reach the
end of the snapshotted length even for an empty suffix.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.Window
open Values

open Outcome (after Follows after_iff)
open ArraySearch (truncate)
open ArrayEdit (relative)
open Ranges (Ops endAt)
open Species (Arguments)

structure Bound (a : Span) (n : Nat) : Prop where
  first : a.first ≤ n
  finish : a.finish ≤ n
  suffix : a.automatic = true → a.finish = n

variable {S : Type} {ops : Ops S} {q : Request} {w : Witness} {v : View}
  {n i d : Nat} {h t : Heap S} {a : Span}

theorem numeric_limit (value : Value) (ready :
    (ops.number h value).map (Outcome.map fun d => relative n (truncate d)) =
      some (.normal i,t)) : i ≤ n := by
  obtain ⟨⟨result,u⟩,_,same⟩ := Assign.map_some ready
  cases result with
  | normal => cases same;exact ArrayEdit.relative_le _ _
  | _ => cases same

theorem end_bound {stop : Value} (ran : endAt ops n h stop = some (.normal i,t)) :
    i ≤ n ∧ (stop = .undef → i = n) := by
  constructor
  · cases stop with
    | primitive d =>
      cases d with
      | undef => cases ran;exact Nat.le_refl _
      | _ => exact numeric_limit _ ran
    | _ => exact numeric_limit _ ran
  · intro undef
    subst stop
    cases ran
    rfl

theorem bound (done : Converted ops v q n h (.normal a,t)) : Bound a n := by
  cases done with
  | normal _ final =>
    cases final with
    | normal endValue same =>
      cases same
      have edge := end_bound endValue
      exact ⟨ArrayEdit.relative_le _ _,edge.1,
        fun auto => edge.2 (of_decide_eq_true auto).2.2⟩

theorem bounded (size : w.length = some n)
    (done : Prepared ops w q h (.normal a,t)) : Bound a n := by
  cases done with
  | convert count ran =>
    rw [ordinary_length _ size] at count
    cases count
    exact bound ran

theorem Bound.total (ready : Bound a n) : a.first + a.count ≤ n := by
  cases Nat.le_total a.first a.finish with
  | inl inside => rw [Span.count,Nat.add_sub_of_le inside];exact ready.finish
  | inr empty => rw [Span.count,Nat.sub_eq_zero_of_le empty];exact ready.first

theorem Bound.atIndex (ready : Bound a n) (hit : i < a.count) : a.first+i < n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hit _) ready.total

def Span.view (a : Span) (v : View) := View.mk v.element v.buffer (a.offset v) a.fixed
def Span.alias (a : Span) (w : Witness) (id : ObjectId) :=
  Witness.mk id (a.view w.view) w.capacity

theorem Bound.endOffset (ready : Bound a n) (v : View) :
    a.offset v + a.count*v.element.bytes ≤ v.offset+n*v.element.bytes := by
  unfold Span.offset
  rw [Nat.add_assoc,← Nat.add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ready.total) _

theorem Bound.alias_length (ready : Bound a n) {id : ObjectId}
    (extent : w.capacity = .live (w.view.offset+n*w.view.element.bytes)) :
    (a.alias w id).length = some a.count := by
  rw [Span.alias,extent]
  cases auto : a.automatic with
  | false =>
    have fixed : (a.view w.view).fixed = some a.count := by
      change a.fixed = _
      rw [Span.fixed,auto];rfl
    rw [live_length ((fixed_iff fixed).mpr (ready.endOffset w.view)),fixed]
    rfl
  | true =>
    have track : (a.view w.view).fixed = none := by
      change a.fixed = _
      rw [Span.fixed,auto];rfl
    have fits : a.offset w.view ≤ w.view.offset+n*w.view.element.bytes :=
      Nat.le_trans (Nat.le_add_right _ _) (ready.endOffset w.view)
    rw [tracking_length track fits]
    change some ((w.view.offset+n*w.view.element.bytes -
      (w.view.offset+a.first*w.view.element.bytes)) / w.view.element.bytes) = _
    rw [Nat.add_sub_add_left,← Nat.sub_mul,Nat.mul_div_cancel _ w.view.element.positive,
      Span.count,ready.suffix auto]

end JsProof.Objects.TypedArrays.Window
