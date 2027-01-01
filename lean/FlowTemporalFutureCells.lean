import FlowTemporalFutureGrowth
import FlowTemporalCalendarCells

/-!
The object array, tuple wrappers, fresh symbols and payload-bearing
samples are charged at distinct positions. The cursor proof applies
also to any callback having a fixed per-value allocation count.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFutureComposition
open Objects Objects.Temporal TemporalFuture
open TemporalInvalid (Realm Ready text)
open GeneratorMeta (V key ascii)
open Values (Text Number)
open TemporalConstruct (Input Literal)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff bind_iff
  checkAt checkAt_iff path path_iff binding binding_iff)
open TemporalInvalidComposition (test_step)
open Flow (Runs)
variable {S : Type} {w t u z h : World S} {r : Realm} {p : TemporalFuture.Program}
  {strict : Bool} {sys : Machine S} {i j k n m : Nat} {global : Object}
  {x : Text} {args : List V} {f : Family} {v : Payload} {env : CalendarId.Host}


open TemporalCalendar (Cell Row Sample)
variable {vs : List V} {rows : List Row} {cells : List Cell}

def sampleObjects : Sample → Nat
  | .scalar _ | .symbol => 0
  | .empty | .duration => 1

def sampleSymbols : Sample → Nat
  | .symbol => 1
  | _ => 0

def rowObjects : List Row → Nat
  | [] => 0
  | row::xs => (sampleObjects row.sample + (if row.label.isSome then 1 else 0)) + rowObjects xs

def rowSymbols : List Row → Nat
  | [] => 0
  | row::xs => sampleSymbols row.sample + rowSymbols xs

theorem array_growth (made : TemporalTypes.Literal r w vs i t) :
    Growth w t 1 0 := by
  obtain ⟨_,_,_,rfl⟩ := made
  exact push _ _ _

theorem sample_growth {sample : Sample} {x : V} (made : TemporalCalendar.Make r w sample x t) :
    Growth w t (sampleObjects sample) (sampleSymbols sample) := by
  cases made with
  | scalar => exact unchanged _
  | symbol => exact ⟨World.unchanged _,rfl,rfl⟩
  | empty => exact push _ _ _
  | duration h => exact constructed h

theorem wrap_growth {x y : V} {label : Option Text} (made : TemporalCalendar.Wrap r w x label y t) :
    Growth w t (if label.isSome then 1 else 0) 0 := by
  cases made with
  | direct => exact unchanged _
  | paired => exact push _ _ _

theorem cells_growth (h : TemporalCalendar.Evaluate r w rows cells t) :
    rows.length = cells.length ∧ Growth w t (rowObjects rows) (rowSymbols rows) := by
  induction h with
  | empty => exact ⟨rfl,unchanged _⟩
  | cons made wrapped _ ih =>
    exact ⟨congrArg Nat.succ ih.1,add (add (sample_growth made) (wrap_growth wrapped)) ih.2⟩

theorem literal_growth (h : TemporalCalendar.Built r w rows cells i t) :
    rows.length = cells.length ∧ Growth w t (rowObjects rows + 1) (rowSymbols rows) := by
  obtain ⟨_,made,arr⟩ := h
  obtain ⟨size,ext⟩ := cells_growth made
  exact ⟨size,add ext (array_growth arr)⟩

theorem walk_growth {op : TemporalTypes.Action S}
    (each : ∀ {x w t}, op x w t → Growth w t 1 0) (h : TemporalTypes.Walk op i n w k vs t) :
    Growth w t vs.length 0 := by
  induction h with
  | done => exact unchanged _
  | more _ _ _ act _ ih =>
    have both := add (each act) ih
    rw [Nat.add_comm 1] at both
    exact both

theorem tuple_growth {op : TemporalInfinity.Step S Cell} {pairs : Bool}
    (each : ∀ {x w t}, op x w t → Growth w t 1 0) (h : TemporalCalendar.Walk pairs op i n w k cells t) :
    Growth w t cells.length 0 := by
  induction h with
  | done => exact unchanged _
  | more _ _ _ act _ ih =>
    have both := add (each act) ih
    rw [Nat.add_comm 1] at both
    exact both

end JsProof.Test262.TemporalFutureComposition
