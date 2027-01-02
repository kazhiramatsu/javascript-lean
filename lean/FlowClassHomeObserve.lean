import FlowClassHomeOperator

/-! Check the realm of a raised exception through two actual property reads. The exporting realm and the expected realm need not coincide. -/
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

def observe (out : Output) : Expected → Code Unit
  | .text s => expectTrue (decide (out = .normal (.primitive (.text s))))
  | .typeError origin =>
    match out with
    | .throwValue (.object i) =>
      (getId i "constructor" (error origin) 3).bind fun _ =>
        getId (offset origin) "TypeError" (error origin) 3
    | _ => .blocked "expected TypeError object"

theorem observation_iff {reply expected} :
    Expected.matches reply expected = true ↔ Observed reply expected := by
  refine ⟨observed,?_⟩
  intro seen
  cases seen with
  | text ok => exact decide_eq_true ok
  | typeError kind ctor global =>
    rw [Expected.matches,kind]
    exact Bool.and_eq_true_iff.mpr ⟨data_iff.mpr ctor,data_iff.mpr global⟩

theorem observe_iff {out e} :
    Runs machine (observe out e) h () t ↔ Observed (out,h) e ∧ h = t := by
  rw [←observation_iff]
  cases e with
  | text s =>
    rw [observe,(Confirms.test ..).run]
    exact and_congr Iff.rfl eq_comm
  | typeError origin =>
    rcases out with _|_|(_|i|_) <;> try solve |
      exact ⟨fun no => (by cases no),fun no => (by cases no.1)⟩
    rw [observe,Runs.bind_iff]
    change _ ↔ (_ && _) = true ∧ _
    rw [Bool.and_eq_true_iff]
    constructor
    · rintro ⟨_,_,first,last⟩
      obtain ⟨yes,rfl⟩ := data_read.mp first
      obtain ⟨ctor,same⟩ := data_read.mp last
      exact ⟨⟨yes,ctor⟩,same⟩
    rintro ⟨⟨yes,ctor⟩,rfl⟩
    exact ⟨(),_,data_read.mpr ⟨yes,rfl⟩,data_read.mpr ⟨ctor,rfl⟩⟩

end JsProof.Test262.StringMethod.HomeFlow
