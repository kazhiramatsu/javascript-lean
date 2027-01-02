import FlowResizeExhaustedCommand
import FlowLinearRoute

/-! Keep the entire final buffer, heap and cursor. The source program
must reach a closed cursor, even after further resize commands. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeExhausted
open TypedRABExhausted (iteratorId Command Pair)
open IteratorResize (layout)
open IteratorIndexed (Level base)
open Objects.Iteration
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
variable {p : TypedRABExhausted.Program} {le done : Bool} {b t : Block}
  {w z : Level} {i j n : Nat} {v : Values.Datum} {q : Pair} {xs ys : List Command}
open TypedResizeComposition (adjust adjust_iff)


inductive Step (p : TypedRABExhausted.Program) (le : Bool) : Frame → Command → Frame → Prop
  | resize {n : Nat} {b t : Block} {w : Level} : Trace (adjust 0 n true) b true t → Step p le (b,w) (.resize n) (t,w)
  | check {b : Block} {w : Level} {q : Pair} : Measured p b q → Step p le (b,w) (.check q) (b,w)
  | next {b : Block} {w z : Level} {done : Bool} {v : Values.Datum} {i : Nat} :
      Reply p le b w done v i z → Step p le (b,w) (.next done v) (b,z)

def route (p : TypedRABExhausted.Program) (le : Bool) : Flow.Linear.Route.Model Frame Command where
  run := run p le
  step := Step p le
  realizes := by
    intro a c d h
    cases h with
    | resize ok => exact resized ok
    | check ok => exact measured ok
    | next ok => exact requested ok

def Path (p : TypedRABExhausted.Program) (le : Bool) (b : Block) (w : Level)
    (xs : List Command) (t : Block) (z : Level) :=
  Flow.Linear.Route.Path (route p le) (b,w) xs (t,z)

def Executed (p : TypedRABExhausted.Program) (le : Bool) (xs : List Command) (b : Block) (w : Level) :=
  ∃ t z, Path p le b w xs t z ∧ z.cursor.source = none

theorem executed_iff : Executed p le xs b w ↔ TypedRABExhausted.Trace p le xs b w := by
  constructor
  · induction xs generalizing b w with
    | nil =>
      rintro ⟨t,z,h,last⟩
      cases Flow.Linear.Route.nil.mp h
      exact .endState last
    | cons c xs ih =>
      rintro ⟨t,z,h,last⟩
      obtain ⟨a,step,tail⟩ := Flow.Linear.Route.cons.mp h
      change Step p le (b,w) c a at step
      cases step with
      | resize ok => exact .resize (adjust_iff.mp ok) (ih ⟨t,z,tail,last⟩)
      | check ok => exact .checks (measured_iff.mp ok) (ih ⟨t,z,tail,last⟩)
      | next ok => exact .next (reply_iff.mp ok) (ih ⟨t,z,tail,last⟩)
  · intro h
    induction h with
    | endState eq => exact ⟨_,_,Flow.Linear.Route.nil.mpr rfl,eq⟩
    | resize ok _ ih =>
      obtain ⟨t,z,h,last⟩ := ih
      exact ⟨t,z,Flow.Linear.Route.cons.mpr ⟨_,Step.resize (adjust_iff.mpr ok),h⟩,last⟩
    | checks ok _ ih =>
      obtain ⟨t,z,h,last⟩ := ih
      exact ⟨t,z,Flow.Linear.Route.cons.mpr ⟨_,Step.check (measured_iff.mpr ok),h⟩,last⟩
    | next ok _ ih =>
      obtain ⟨t,z,h,last⟩ := ih
      exact ⟨t,z,Flow.Linear.Route.cons.mpr ⟨_,Step.next (reply_iff.mpr ok),h⟩,last⟩

theorem trace (path : Path p le b w xs t z) :
    Trace (Flow.Series.compile (run p le) xs) (b,w) () (t,z) := Flow.Linear.Route.trace path

theorem append : Path p le b w (xs ++ ys) t z ↔
    ∃ u a, Path p le b w xs u a ∧ Path p le u a ys t z := by
  constructor
  · intro h
    obtain ⟨⟨u,a⟩,left,right⟩ := Flow.Linear.Route.append.mp h
    exact ⟨u,a,left,right⟩
  · rintro ⟨u,a,left,right⟩
    exact Flow.Linear.Route.append.mpr ⟨(u,a),left,right⟩

end JsProof.Test262.ResizeExhausted
