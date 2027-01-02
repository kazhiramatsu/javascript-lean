import FlowClassStringSurfaceWrite

/-! Confirm the descriptor first. Hidden and count assertions use
    the resulting exclusion for every admissible enumeration, without
    assuming an implementation-specific enumeration order. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringSurface.SurfaceFlow
open Objects
open Flow.Linear (effect sequence machine expectTrue Confirms fetch insist)
open Flow.Linear.Gate (receiving allowed)
open Flow.Linear.Commands (receipt)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V fire fires)
open StringLocked.LockedFlow (data data_iff probe probe_iff delete_modes)
open StringLocked (Locked)
open StringMutation.MutationFlow (resolve resolve_effect requireObject object_iff inherited
  inherited_effect assign assign_iff)
open StringRaw.RawFlow (store store_iff)
open RegExpMatch.AccessFlow (load)
open Values (Text)

def request (i : ObjectId) (k : Key) (p : Probe) (v : V) : Code Unit :=
  match p with
  | .present | .hidden => .done ()
  | .count n => expectTrue (decide (n = 0))
  | .verifyDelete | .delete => deletion i k
  | .verifyWrite x => tryPlan i k v x
  | .verifyFlags w e c => flags i k v w e c

def verify (i : ObjectId) (k : Key) (p : Probe) : Code Unit :=
  (data i k).bind (request i k p)

theorem verify_iff {h i k p t} : Flow.Runs machine (verify i k p) h () t ↔ Passed h i k p t := by
  rw [verify,Flow.Runs.bind_iff,Passed]
  constructor
  · rintro ⟨v,_,read,tests⟩
    obtain ⟨ok,rfl⟩ := data_iff.mp read
    refine ⟨v,ok,?_⟩
    cases p with
    | present => cases tests; rfl
    | hidden => cases tests; exact ⟨ok.hidden,rfl⟩
    | count => exact (count_iff ok).mp tests
    | delete | verifyDelete => exact (deletion_iff ok).mp tests
    | verifyWrite => exact tried_iff.mp tests
    | verifyFlags => exact flags_iff.mp tests
  rintro ⟨v,ok,checks⟩
  refine ⟨v,h,data_iff.mpr ⟨ok,rfl⟩,?_⟩
  cases p with
  | present => cases checks; exact .done
  | hidden => obtain ⟨_,rfl⟩ := checks; exact .done
  | count => exact (count_iff ok).mpr checks
  | delete | verifyDelete => exact (deletion_iff ok).mpr checks
  | verifyWrite => exact tried_iff.mpr checks
  | verifyFlags => exact flags_iff.mpr checks

end JsProof.Test262.StringSurface.SurfaceFlow
