import ObjectIteratorJoinOpen
import ObjectAssignPlan

/-!
One requested element. Distinguish errors in the iterator
protocol (propagate directly) from errors after obtaining a value
(close and retain all side effects). Null and undefined leave an
empty field in the text.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Iteration.Join
open Values
open Assignment.Closing (Hooks Closed close close_iff)
open Keyed.Constructor (Reason)

variable {S : Type}

inductive Used (o : Ops S) (r : Ready) (h : Heap S) (first : Bool)
    (acc : Text) (v : Value) : Transition S → Prop where
  | appended (prefixOK : lead r.sep first acc = some front)
      (read : element o h v = some (.normal units,t))
      (fits : ArrayJoin.append front units = some next) :
      Used o r h first acc v (.another next,t)
  | error (prefixOK : lead r.sep first acc = some front)
      (read : element o h v = some (.throwValue e,t))
      (closed : Closed o.hooks t r.record.iterator (.throwValue e) out) :
      Used o r h first acc v (stop out)
  | invalid (prefixOK : lead r.sep first acc = some front)
      (read : element o h v = some (.typeError,t))
      (closed : Closed o.hooks t r.record.iterator .typeError out) :
      Used o r h first acc v (stop out)

inductive Taken (o : Ops S) (r : Ready) (h : Heap S) (first : Bool)
    (acc : Text) : Transition S → Prop where
  | failed (move : Moved o.hooks true r.record h (.failed stage cause,t)) :
      Taken o r h first acc (.stop (failure cause),t)
  | done (move : Moved o.hooks true r.record h (.exhausted,t)) :
      Taken o r h first acc (.stop (.normal acc),t)
  | item (move : Moved o.hooks true r.record h (.item v,t))
      (used : Used o r t first acc v out) : Taken o r h first acc out

variable {o : Ops S} {r : Ready} {h t u : Heap S} {first : Bool}
  {acc : Text} {v e : Value} {out : Transition S}

theorem append_iff : append o r h first acc v = some out ↔ Used o r h first acc v out := by
  constructor
  · intro ok
    obtain ⟨front,a,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨c,t⟩,b,ok⟩ := Assign.bind_some_iff.mp ok
    cases c with
    | normal x =>
      obtain ⟨_,fits,eq⟩ := Assign.bind_some_iff.mp ok
      cases eq
      exact .appended a b fits
    | throwValue e =>
      obtain ⟨_,closed,eq⟩ := Assign.bind_some_iff.mp ok
      cases eq
      exact .error a b (close_iff.mp closed)
    | typeError =>
      obtain ⟨_,closed,eq⟩ := Assign.bind_some_iff.mp ok
      cases eq
      exact .invalid a b (close_iff.mp closed)
  · intro used
    cases used with
    | appended a b c =>
      rw [append,a,b]
      exact Assign.bind_some_iff.mpr ⟨_,rfl,Assign.bind_some_iff.mpr ⟨_,rfl,
        Assign.bind_some_iff.mpr ⟨_,c,rfl⟩⟩⟩
    | error a b c | invalid a b c =>
      rw [append,a,b]
      exact Assign.bind_some_iff.mpr ⟨_,rfl,Assign.bind_some_iff.mpr ⟨_,rfl,
        Assign.bind_some_iff.mpr ⟨_,close_iff.mpr c,rfl⟩⟩⟩

theorem tick_iff : tick o r h first acc = some out ↔ Taken o r h first acc out := by
  constructor
  · intro ok
    obtain ⟨⟨m,t⟩,got,rest⟩ := Assign.bind_some_iff.mp ok
    cases m with
    | failed => cases rest;exact .failed (step_iff.mp got)
    | exhausted => cases rest;exact .done (step_iff.mp got)
    | item => exact .item (step_iff.mp got) (append_iff.mp rest)
  · intro a
    cases a with
    | failed got | done got => rw [tick,got.run];rfl
    | item got used => rw [tick,got.run];exact append_iff.mpr used

theorem value_throws {front} {z : Outcome S Text}
    (got : Moved o.hooks true r.record h (.item v,t)) (room : lead r.sep first acc = some front)
    (bad : element o t v = some (.throwValue e,u))
    (closed : Closed o.hooks u r.record.iterator (.throwValue e) z) :
    tick o r h first acc = some (.stop (.throwValue e),z.2) := by
  have order := tick_iff.mpr (Taken.item got (Used.error room bad closed))
  rw [stop,(close_throw closed).1] at order
  exact order

end JsProof.Objects.Iteration.Join
