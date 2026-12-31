import Test262IntlTemporalOverlapRender
import Test262IntlTemporalOverlapRead
import ObjectIntlTemporalOverlapLegacy

/-!
The 36 calls have a fixed evaluation order. Each assertion observes
one completion and the comparison binding created earlier. A TypeError
returns to assert.throws so the following calls remain reachable.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalOverlap
open Values (Text Number)
open Objects


open Intl.TemporalOverlap
open IntlTemporalEra (Form)
open Intl.Options (ascii)

open Temporal (World)
open IntlTemporalEra (Proto)

def Saved (h : Service m) : Reference → Prop
  | .date s => Encodes m (h.rows (full s)) (h.data.display (full s))
  | .wallTime => run h.data .long (.plain .dateTime) = .normal (h.data.display unzonedRequest) ∧
    Encodes m (h.rows unzonedRequest) (h.data.display unzonedRequest)

theorem saved (h : Service m) (r) : Saved h r := by
  cases r with
  | date s => exact (h.fits _ (.base s)).2
  | wallTime =>
    refine ⟨?_,(h.fits _ .time).2⟩
    rw [run,plainTime];rfl

def Earlier (s : Setting) (k : Subject) : Reference → Prop
  | .date r => r = s ∨ (s = .combined ∧ (r = .hour ∨ r = .month))
  | .wallTime => s = .long ∧ k = .plain .time

theorem earlier (s k) : Earlier s k (reference s k) := by
  cases k with
  | instant => cases s <;> unfold Earlier reference <;> exact .inl rfl
  | plain shape =>
    cases s <;> cases shape <;> first
      | exact Or.inl rfl
      | exact Or.inr ⟨rfl,Or.inl rfl⟩
      | exact Or.inr ⟨rfl,Or.inr rfl⟩
      | exact And.intro rfl rfl

def Live (w : World Unit) (h : Service m) (s : Setting) (k : Subject) :=
  ∃ i, w.internal i = some (value k) ∧
    (∀ ops, Intl.DateKind.Converted w.slots ops w.heap (.object i) (.object i) w.heap) ∧
    ∀ (brand : Intl.Slots) owner, brand owner Intl.Service.dateTime.name = true →
      ∀ ops, Intl.DateKind.run brand w.slots ops w.heap (.object owner) (.object i)
        (.object i) (execute s k h.data) = some (run h.data s k,w.heap)

structure Observed (w : World Unit) (h : Service m) (s : Setting) (k : Subject) (check : Check)
    : Prop where
  receiver : Live w h s k
  noOverlap : run h.data s k = .typeError ↔ project s k = none
  identity : ∀ p, Intl.DateCollapse.collapses p (atTime k) (atTime k) = true
  produced : run h.data s k = .typeError ∧ project s k = none ∨
    ∃ r, target s k = some r ∧ run h.data s k = .normal (h.data.display r) ∧
      Encodes m (h.rows r) (h.data.display r)
  available : Earlier s k (reference s k) ∧ Saved h (reference s k)
  succeeds : Accept h.data (run h.data s k) check

inductive Execution (w : World Unit) (h : Service m) :
    List (Setting × Subject) → List Check → Prop
  | done : Execution w h [] []
  | step : Observed w h s k c → Execution w h ks cs → Execution w h ((s,k)::ks) (c::cs)

theorem execution {w} (h : Service m) (ready : ∀ k, Bound w k) (ks) :
    Execution w h ks (ks.map fun p => forecast p.1 p.2) := by
  induction ks with
  | nil => exact .done
  | cons pair ks ih =>
    rcases pair with ⟨s,k⟩
    exact .step ⟨reached (ready k) s h.data,raises ..,fun p => sameRange p k,result h,
      ⟨earlier s k,saved h _⟩,accepts s k h.data h.smaller⟩ ih

structure Passed (p : Program) : Prop where
  ordinary : Legacy
  numeric : ∀ k, (input k).Valid (value k)
  civil : ∀ s, wall (value (.plain s)) = some (atTime (.plain s))
  checked : ∀ proto w, ∃ u, Creates proto w arguments u ∧
    ∀ h : Service p.form, Execution u h schedule p.assertions

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,decide_eq_true_eq] at ok
  refine ⟨legacy,valid,wallClock,?_⟩
  intro proto w
  obtain ⟨u,created,_,ready⟩ := constructed proto w arguments
  refine ⟨u,created,?_⟩
  intro h
  rw [ok]
  refine execution h (fun k => ready k ?_) _
  cases k with
  | instant => exact .head _
  | plain shape =>
    cases shape <;> repeat first | exact List.Mem.head _ | apply List.Mem.tail

end JsProof.Test262.IntlTemporalOverlap
