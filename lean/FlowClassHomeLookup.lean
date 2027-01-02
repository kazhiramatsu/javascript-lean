import FlowClassBorrowRead
import FlowClassToPrimitiveExotic
import FlowClassLinearFallback
import FlowClassConfirm
import Test262StringMethod

/-! The projected intrinsic reads require ordinary data properties. A getter returning the expected object by coincidence cannot witness the universal property. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringMethod.HomeFlow
open Objects
open StringHome
open Values (Datum Text)
open PrimitiveHome (key)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms isolate)
open BoxedMethod.MethodFlow (fire dispatches)
open BoxedBrand (Slots)
variable {h t : StringHome.World} {i j f : Nat} {r : Ref} {s : Text}

abbrev Code := Flow.Linear.Code StringHome.World
abbrev V := Objects.Value
abbrev Output := Objects.Completion V

def quiet : Calls Slots := fun _ _ _ h => (.typeError,h)

def lookup (i : ObjectId) (name : String) (self : V) (id : ObjectId) (fuel : Nat) : Code Unit :=
  (Flow.OrdinaryAccess.get (fire quiet) i (key name) self fuel).bind fun
  | .normal (.object j) => expectTrue (decide (j = id))
  | _ => .blocked "expected intrinsic object"

theorem lookup_iff {name self} :
    Runs machine (lookup i name self j f) h () t ↔
    Get quiet h i (key name) self f (.normal (.object j),t) := by
  rw [lookup,Runs.bind_iff,Objects.get_iff,←Flow.OrdinaryAccess.get_iff (dispatches quiet)]
  constructor
  · rintro ⟨((_|k|_)|_|_),u,hit,rest⟩ <;> try solve | cases rest
    obtain ⟨same,rfl⟩ := (Confirms.test ..).run.mp rest
    cases of_decide_eq_true same
    exact hit
  intro run
  exact ⟨.normal (.object j),t,run,(Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩⟩

theorem data_read {name self} :
    Runs machine (lookup i name self j 3) h () t ↔ sees h i name j = true ∧ h = t := by
  rw [lookup_iff]
  constructor
  · rintro ⟨hit,src,read⟩
    rw [sees,src.run]
    rcases hit with _|⟨owner,(_|_)⟩
    · cases read
    · cases read; exact ⟨decide_eq_true rfl,rfl⟩
    rename_i get set e c
    cases get <;> cases read
  rintro ⟨seen,rfl⟩
  exact observes seen self quiet

theorem data_iff {name} :
    sees h i name j = true ↔ StringHome.Read h i name j 3 :=
  ⟨fun ok => observes ok _,fun ok => (data_read.mp (lookup_iff.mpr (ok quiet))).1⟩

end JsProof.Test262.StringMethod.HomeFlow
