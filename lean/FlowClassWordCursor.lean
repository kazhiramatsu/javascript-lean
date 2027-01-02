import FlowClassWordScan

/-! Compute the reply from the actual cursor. The suspended and done
    branches perform neither a matcher lookup nor an input scan. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpWord.WordFlow
open Objects
open Values (Text Number)
open Flow (Runs)
open Flow.Linear (machine effect sequence expectTrue Confirms)
open Flow.ResultAllocation (Padding make created_iff)
open RegExpActions.AdvanceFlow (read read_iff)
open Strings.WordPattern (Cursor Reply Step single hit miss done)
open Strings.RegExpIteration (Item Match)
open Strings.Composition (text)
open StringScripts (World State proto)
open StringScripts.StringFlow (Code V allocate fires fire)
open PrimitiveHome (key)
variable {h t : World} {g : Bool} {s : Text} {c : Cursor} {r : Reply} {v : V}
  {i u j : Nat} {pad : Padding}

open Strings.WordPattern (resume)
variable (live : Live v c h) (small : s.length ≤ ArraySearch.limit) (valid : c.valid g s)

def matchPlan (g : Bool) (s : Text) : Cursor → Code Reply
  | .completed | .afterSingle => .done done
  | .ready n =>
    let start := if g then ArraySearch.toLength (ArraySearch.truncate (.ofNat n)) else 0
    (search start s).bind fun
      | none => .done (miss g)
      | some (i,u) => .done (hit g s i u)

theorem match_effect (g s c h) : effect (matchPlan g s c) h = some (resume g s c,h) := by
  cases c with
  | completed | afterSingle => rfl
  | ready n =>
    rw [matchPlan,resume]
    dsimp only
    rw [sequence,search_effect]
    cases Strings.WordPattern.scan .. <;> rfl

def next (v : V) (g : Bool) (s : Text) (c : Cursor) : Code Reply :=
  (inherited generatorId IteratorObjects.nextKey (.object RegExpIterator.nextId)).bind fun _ =>
  (expectTrue (IteratorObjects.accepts generatorId (.object generatorId))).bind fun _ =>
  (consult v c).bind fun _ => matchPlan g s c

include live small valid in
theorem next_iff : Runs machine (next v g s c) h r t ↔ Step g s c r ∧ t = h := by
  have run : Runs machine (next v g s c) h (resume g s c) h :=
    .bind (saw live.method) (.bind ((Confirms.test ..).run.mpr ⟨rfl,rfl⟩)
      (.bind (consulted_run (consulted live small valid))
        (Flow.Linear.runs_iff.mpr (match_effect ..))))
  rw [Flow.Linear.runs_iff,Flow.Linear.runs_iff.mp run,← Strings.WordPattern.resume_iff small valid]
  exact ⟨fun ok => by cases ok;exact ⟨rfl,rfl⟩,fun ⟨eq,back⟩ => by rw [eq,back]⟩

end JsProof.Test262.RegExpWord.WordFlow
