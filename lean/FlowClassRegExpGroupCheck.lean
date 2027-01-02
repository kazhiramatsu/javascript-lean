import FlowClassRegExpGroupLength

/-! Expose the freedom left by the allocation postcondition. The
    executable checker always uses the empty suffix. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpGroupView.ArrayFlow
open Objects
open Values (Datum)
open StringScripts (World)
open StringScripts.StringFlow (Code)
open Flow (Runs)
open Flow.Linear (machine effect sequence expectTrue Confirms)
open RegExpArray (Pair compare Compared loop Iterated)
open RegExpArray.ArrayFlow (compareAt compare_effect compared_iff sample sample_effect
  saw_iff loopAt loop_effect loop_checked)
open RegExpExecArguments (read Saw)
open Assign (lengthKey)

def compareArray (rest : List Object) (actual : ObjectId) (xs : List Datum) : Code Unit :=
  (Flow.Enumeration.withTail factory (elements xs) rest).bind fun i =>
    verify ⟨i,actual⟩ xs.length

theorem compared_iff {h i xs t} :
    (∃ rest, Runs machine (compareArray rest i xs) h () t) ↔ ComparedTo h i xs t := by
  constructor
  · rintro ⟨rest,ran⟩
    obtain ⟨j,u,made,pass⟩ := Runs.bind_iff.mp ran
    obtain ⟨_,left,len,visits,rfl⟩ := verify_iff.mp pass
    exact ⟨j,Flow.Enumeration.withTail_iff.mp ⟨rest,made⟩,left,len,visits⟩
  rintro ⟨j,made,left,len,visits⟩
  obtain ⟨rest,built⟩ := Flow.Enumeration.withTail_iff.mpr made
  exact ⟨rest,.bind built (verify_iff.mpr ⟨fits made,left,len,visits,rfl⟩)⟩

theorem exact_compare {h i xs t} :
    Runs machine (compareArray [] i xs) h () t ↔ checkArray h i xs = some t := by
  rw [compareArray,Runs.bind_iff,checkArray]
  constructor
  · rintro ⟨j,u,made,pass⟩
    obtain ⟨yes,rfl⟩ := (verify_effect ..).run.mp pass
    rw [Flow.Enumeration.empty_tail.mp made]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    exact ite_eq_left yes
  intro hit
  obtain ⟨⟨j,u⟩,built,seen⟩ := Assign.bind_some_iff.mp hit
  dsimp only at seen
  split at seen
  · next valid =>
    cases seen
    exact ⟨j,t,Flow.Enumeration.empty_tail.mpr built,(verify_effect ..).run.mpr ⟨valid,rfl⟩⟩
  next => cases seen

end JsProof.Test262.RegExpGroupView.ArrayFlow
