import FlowClassRegExpSplitObservation
import FlowSeries

/-! A row mutates a binding, borrows @@split and checks all expected
    bindings in the resulting heap. A prefix and a suffix share the same
    intermediate world, including effects preceding a caught exception. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSplitDynamic.SplitFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving changed)
open Flow.Linear.Commands (receipt)
open StringScripts (World State proto)
open StringScripts.StringFlow (V Code OutcomeCode fire fires allocate raise)
open RegExpClosures (write localVar read_back)
open RegExpMatch.AccessFlow (path path_effect resolves)
open Values (Text Datum)

open RegExpSplitBorrow.BorrowFlow (request request_iff)

def row (s : Site) (r : Row) : Code Unit :=
  (mutate r.update).bind fun _ =>
    (request (table s) s.ops s.i r.request).bind fun _ => assertAll r.checks

theorem row_iff {s r h u} :
    Runs machine (row s r) h () u ↔ Step s h r u := by
  rw [row,Runs.bind_iff]
  constructor
  · rintro ⟨_,t,first,next⟩
    obtain ⟨_,w,hit,last⟩ := Runs.bind_iff.mp next
    obtain ⟨seen,rfl⟩ := assertions_iff.mp last
    exact ⟨t,mutate_iff.mp first,(request_iff (table_valid s) rfl).mp hit,seen⟩
  rintro ⟨t,first,hit,seen⟩
  exact ⟨(),t,mutate_iff.mpr first,.bind ((request_iff (table_valid s) rfl).mpr hit)
    (assertions_iff.mpr ⟨seen,rfl⟩)⟩

theorem row_exact {s r h u} : Runs machine (row s r) h () u ↔ step s h r = some u := by
  refine ⟨?_,fun hit => row_iff.mpr (stepped hit)⟩
  intro ran
  obtain ⟨t,first,hit,seen⟩ := row_iff.mp ran
  have change_eq : change h r.update = some t := by
    generalize r.update = a at first ⊢
    cases first with
    | none => rfl
    | write init _ =>
      have exec := Flow.Linear.runs_iff.mp (value_iff.mpr init)
      rw [value_effect] at exec
      rw [change,exec]
      rfl
  have success := executed_request.mp ((request_iff (table_valid s) rfl).mpr hit)
  have checks := ((asserted ..).run.mp (assertions_iff.mpr ⟨seen,rfl⟩)).1
  rw [step,change_eq]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [success]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  exact ite_eq_left checks

def rows (s : Site) (xs : List Row) := Flow.Series.compile (row s) xs

theorem rows_iff {s xs h t} : Runs machine (rows s xs) h () t ↔ History s h xs t := by
  unfold rows
  induction xs generalizing h with
  | nil => rw [Flow.Series.empty]; exact ⟨by rintro rfl;exact .nil,by intro all;cases all;rfl⟩
  | cons x xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,one,tail⟩; exact .cons (row_iff.mp one) (ih.mp tail)
    intro all
    cases all with
    | cons one tail => exact ⟨_,row_iff.mpr one,ih.mpr tail⟩

theorem rows_exact {s xs h t} : Runs machine (rows s xs) h () t ↔ run s h xs = some t := by
  refine ⟨?_,fun hit => rows_iff.mpr (history hit)⟩
  rw [rows_iff]
  intro ran
  induction ran with
  | nil => rfl
  | cons one _ ih =>
    rw [run,row_exact.mp (row_iff.mpr one)]
    exact ih

theorem resume_rows {s before h u} (executed : History s h before u) (after t) :
    Runs machine (rows s (before ++ after)) h () t ↔ Runs machine (rows s after) u () t := by
  induction executed with
  | nil => exact Iff.rfl
  | cons one _ ih =>
    rw [rows,List.cons_append,Flow.Series.cons]
    constructor
    · rintro ⟨mid,ran,tail⟩
      have eq := Option.some.inj ((row_exact.mp ran).symm.trans (row_exact.mp (row_iff.mpr one)))
      subst mid
      exact ih.mp tail
    intro hit
    exact ⟨_,row_iff.mpr one,ih.mpr hit⟩

end JsProof.Test262.RegExpSplitDynamic.SplitFlow
