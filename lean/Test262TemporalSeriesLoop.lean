import Test262TemporalSeriesTable

/-!
A table is evaluated in source order. The sequence of callbacks or
body executions carries the original calendar slots through every
allocation. Fresh inner dates are never inserted into the Script scope.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalSeries
open Objects.Temporal Objects.Temporal.Civil

open Objects
open GeneratorMeta (V key str)
open TopLevel (Env)
open TemporalMerge (Params Calendars Live At Ready put)
open TemporalDay (Statement State Dates Trial Step Host Extension same)

def Loop.check (l : Loop) (p : Params) (d : Dates) :=
  !l.rows.isEmpty && decide (l.rows.length ≤ Arrays.maxLength) && l.rows.all (l.good p d)

def Iterated (strict : Bool) (r : Host) (p : Params) (l : Loop) (opt : ObjectId) (e : Env)
    (w : World S) (store : Calendars) (t : World S) (later : Calendars) :=
  ∃ entries a u z, TemporalRound.Rows (write r l.mode) w l.rows entries u ∧
    TemporalTypes.Literal r.base u (entries.map Prod.snd) a z ∧
    lengthAt z a l.rows.length ∧ Visit strict r p l opt e a l.rows.length 0 entries z store t later

variable {S : Type} {p : Params} {w : World S} {r : Host} {e : Env} {d : Dates}
  {store : Calendars} {opt : ObjectId} {l : Loop}

theorem eachGood {xs : List Row} {x : Row} (ok : xs.all (l.good p d))
    (mem : x ∈ xs) : l.good p d x := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    have both := Bool.and_eq_true_iff.mp ok
    cases mem with
    | head => exact both.1
    | tail _ h => exact ih both.2 h

theorem iterate (strict : Bool) (ready : State r p opt d e w store) (ok : l.check p d) :
    ∃ t later, Iterated strict r p l opt e w store t later ∧ Extension w store t later := by
  obtain ⟨pre,all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,bound⟩ := Bool.and_eq_true_iff.mp pre
  obtain ⟨entries,u,built,wu,shown⟩ := TemporalRound.pack w (prepare r l.mode l.rows)
  have small : (entries.map Prod.snd).length ≤ Arrays.maxLength := by
    rw [List.length_map,built.length]
    exact of_decide_eq_true bound
  obtain ⟨a,z,made,items,uz⟩ := TemporalTypes.literal r.base u small
  rw [List.length_map,built.length] at items
  have wz := same (World.append wu uz) store
  obtain ⟨t,later,steps,last⟩ := visit (l := l) strict (ready.extend wz) items
    (fun b h => eachGood all (built.source b h))
    (fun b h _ ex => shown b h _ (World.append uz ex))
  exact ⟨t,later,⟨entries,a,u,z,built,made,(items.2 _ (World.unchanged _)).1,steps⟩,wz.trans last⟩

end JsProof.Test262.TemporalSeries
