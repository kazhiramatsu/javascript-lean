import FlowClassGeneratorLaunch
import FlowClassRegExpGeneratorFields

/-! Resolve next at every turn. Query the current exec and lastIndex
    only on the active branch, including for a non-callable override. -/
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

def inherited (id : ObjectId) (k : Key) (want : V) : Code Unit :=
  (Flow.OrdinaryAccess.get fire id k (.object id) 2).bind fun
  | .normal actual => expectTrue (decide (actual = want))
  | _ => .blocked "abrupt read"

theorem saw {id k}
    (ok : Get StringScripts.getter h id k (.object id) 2 (.normal v,h)) :
    Runs machine (inherited id k v) h () h :=
  .bind ((Flow.OrdinaryAccess.get_iff fires ..).mpr (Objects.get_iff.mp ok))
    ((Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩)

def accepted : V → Bool
  | .object i => decide (i = StringMatchIterator.builtinExec)
  | _ => true

theorem recognized (ok : Builtin v) : accepted v = true := by
  cases ok <;> rfl

def consult (v : V) : Cursor → Code Unit
  | .completed | .afterSingle => .done ()
  | .ready n =>
    (inherited matcherId exec v).bind fun _ =>
    (expectTrue (accepted v)).bind fun _ =>
    (read matcherId last (.primitive (.number (.ofNat n)))).bind fun _ =>
      expectTrue (decide (ArraySearch.toLength (ArraySearch.truncate (.ofNat n)) = n))

theorem consulted_run (ok : Consulted v h c) : Runs machine (consult v c) h () h := by
  cases ok with
  | inactive | nonGlobal => exact .done
  | active found builtin loaded length =>
    exact .bind (saw found) (.bind ((Confirms.test ..).run.mpr ⟨recognized builtin,rfl⟩)
      (.bind (read_iff.mpr ⟨loaded,rfl⟩) ((Confirms.test ..).run.mpr ⟨decide_eq_true length,rfl⟩)))

end JsProof.Test262.RegExpWord.WordFlow
