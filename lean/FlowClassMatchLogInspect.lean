import FlowClassMatchLogExecute

/-! Sequential assertions read the saved log's length and the requested entries on the same heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpMatchOrder.OrderFlow
open Objects
open Values (Text Datum)
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.Linear (machine effect sequence onBlocked resume_effect expectTrue Confirms)
open Flow.Linear.Commands (receipt)
open RegExpCursor.CursorFlow (literalFields record_effect)
open RegExpMatch.AccessFlow (check_effect path path_effect resolves)
open StringScripts (World State proto matchKey)
open StringScripts.StringFlow (Code V OutcomeCode allocate dispatch dispatch_effect fire fires)
open RegExpCoercion.CoerceFlow (native native_iff)
variable {h t : World} {l : Log} {s : Text} {c : Context} {x : Actions}
open RegExpMatch (initial borrowedBase loan)
open RegExpMatchError.ErrorFlow (inherit inherited)
open RegExpContext.ContextFlow (Plan heapCell)
open StringFlags.FlagFlow (definePlan define_effect)
open PrimitiveHome (key)
open RegExpIterator (functionPrototype)
open RegExpArray.ArrayFlow (sample sample_effect saw_iff)
variable {p : Program} {q : RegExpMatchAll.Result}

def indices (l : Log) : List (Nat × Datum) → Code Unit
  | [] => .done ()
  | (i,d)::xs => (sample l.id (Assign.indexKey i) d).bind fun _ => indices l xs

theorem index_check (l h xs) : Confirms h (indices l xs) (checkEntries l h xs) := by
  induction xs with
  | nil => rfl
  | cons pair xs ih =>
    obtain ⟨i,d⟩ := pair
    exact (sample_effect ..).conj ih

theorem entries_iff {xs} : checkEntries l h xs = true ↔ Entries l h xs := by
  refine ⟨entries,?_⟩
  intro run
  induction run with
  | nil => rfl
  | cons head _ ih => exact Bool.and_eq_true_iff.mpr ⟨saw_iff.mpr head,ih⟩

def assertions (l : Log) (e : Expected) : Code Unit := .read fun h =>
  ((expectTrue (Harness.same e.internal (count h))).bind fun _ =>
    sample l.id Assign.lengthKey e.length).bind fun _ => indices l e.values

theorem test (l e h) : Confirms h (assertions l e) (checkResult l h e) := by
  rw [Confirms,assertions,effect]
  exact ((Confirms.test ..).conj (sample_effect ..)).conj (index_check ..)

theorem observation {e} : checkResult l h e = true ↔ Observed l h e := by
  refine ⟨observed,?_⟩
  rintro ⟨yes,len,inside⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨yes,saw_iff.mpr len⟩,
    entries_iff.mpr inside⟩

end JsProof.Test262.RegExpMatchOrder.OrderFlow
