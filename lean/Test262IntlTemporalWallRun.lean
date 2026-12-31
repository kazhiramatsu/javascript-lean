import ObjectIntlTemporalWallAssertions
import Test262IntlTemporalWallRead
import Test262IntlTemporalWallBind

/-!
Prove all four outcomes for wall-clock formatting. Keep the first
failure that arises with the alternate readings separate. On the text
path the left operand is false, so the second includes is unreachable.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalWall
open Values (Text Number)
open Objects


open Intl.TemporalWall
open IntlTemporalEra (Form)
open Intl.Options (ascii)

inductive Outcome (w : Temporal.World Unit) (m : Form) (s : Site) : Assertion → Prop
  | contains : m.parts = false → Invocation w s m.range →
    included (text .wall m.range s) yes = .flag true →
    included (text .wall m.range s) no = .flag false → Outcome w m s (.contains yes no)
  | found : m.parts = true → Invocation w s m.range →
    Search (heap m.range (rows .wall m.range s)) m.range s.city 0
      (rows .wall m.range s) (some x) →
    Outcome w m s (.field s.city.field (if m.range then some s.city.side.name else none) x)

theorem success {w} (ready : ∀ x ∈ inputs, Bound w x) (m s) :
    Outcome w m s (expected m s) := by
  have enters := invocation ready s m.range
  unfold expected
  cases yes : m.parts with
  | true => exact .found yes enters (correct ..)
  | false => exact .contains yes enters (found ..) (ruledOut ..)

inductive Executed (w : Temporal.World Unit) (m : Form) :
    List Site → List Assertion → Prop
  | done : Executed w m [] []
  | step : Outcome w m s a → Executed w m rest xs → Executed w m (s::rest) (a::xs)

theorem all {w} (ready : ∀ x ∈ inputs, Bound w x) (m ks) :
    Executed w m ks (ks.map (expected m)) := by
  induction ks with
  | nil => exact .done
  | cons s xs ih => exact .step (success ready m s) ih

inductive Fails (m : Form) : Assertion → Prop
  | left : m.parts = false →
    included (text .shift m.range .day) yes = .flag false →
    Fails m (.contains yes no)
  | unequal : m.parts = true →
    Search (heap m.range (rows .shift m.range .day)) m.range .apia 0
      (rows .shift m.range .day) (some (ascii "31")) →
    ascii "31" ≠ ascii "30" →
    Fails m (.field City.apia.field (if m.range then some City.apia.side.name else none)
      (ascii "30"))

theorem initialFailure (m : Form) : Fails m (expected m .day) := by
  have hit := firstWrong m.range
  unfold expected
  cases yes : m.parts with
  | false => exact .left yes hit.1
  | true =>
    refine .unequal yes ?_ (by decide +kernel)
    have trace := ordered .apia m.range (small .shift m.range .day)
    rw [hit.2] at trace
    exact trace

structure Passed (p : Program) : Prop where
  styles : Shape.dateTime.style = base ∧ Shape.date.style = [.year,.month,.day] ∧
    Shape.time.style = [.period,.hour,.minute]
  getters : ∀ c : City, Intl.DateAccess.Visited c.options
  wallClock : ∀ s c zone, adjust zone true (nanos s c) =
    Intl.DatePrimitive.millis (civil s c)*1000000
  reading : ∀ s c, Intl.TemporalOverlap.wall (value s c) = some (civil s c)
  trace : ∀ proto w, ∃ u, Build proto w inputs u ∧
    Executed u p.form calls p.assertions
  first : ∃ x rest, p.assertions = x::rest ∧ Fails p.form x

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,decide_eq_true_eq] at ok
  refine ⟨adjusted,fun _ => Intl.DateAccess.visited _,ignores,wallClock,?_,?_⟩
  · intro proto w
    obtain ⟨t,made,_,ready⟩ := construct proto w inputs
    rw [ok]
    exact ⟨_,made,all ready p.form _⟩
  · rw [ok]
    exact ⟨_,_,rfl,initialFailure p.form⟩

end JsProof.Test262.IntlTemporalWall
