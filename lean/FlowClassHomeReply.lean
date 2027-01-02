import FlowClassHomeStatement

/-! Each assertion uses its own projected receiver and preserves the shared alias. Store the full outcome, including the exception's allocation heap. -/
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
variable {a : Assertion} {xs ys : List Assertion} {events : List Reply} {p : Program}

inductive History (r : Ref) : List Assertion → List Reply → Prop where
  | nil : History r [] []
  | cons {a : Assertion} {xs events out} : Executes r a.use out → Observed out a.expected →
      History r xs events → History r (a::xs) (out::events)

theorem history_iff :
    Runs machine (Flow.Events.compile (assertion r i) xs) h events t ↔
    History r xs events ∧ h = t := by
  induction xs generalizing events with
  | nil =>
    constructor
    · intro done; cases done; exact ⟨.nil,rfl⟩
    rintro ⟨hist,rfl⟩;cases hist;exact .done
  | cons a xs ih =>
    rw [Flow.Events.cons]
    constructor
    · rintro ⟨out,_,tail,one,more,rfl⟩
      obtain ⟨⟨run,seen⟩,rfl⟩ := assertion_iff.mp one
      obtain ⟨hist,same⟩ := ih.mp more
      exact ⟨.cons run seen hist,same⟩
    rintro ⟨hist,same⟩
    cases hist with
    | cons run seen rest =>
      exact ⟨_,h,_,assertion_iff.mpr ⟨⟨run,seen⟩,rfl⟩,ih.mpr ⟨rest,same⟩,rfl⟩

theorem visits : (∃ events, History r xs events) ↔ BigIntMethod.Visits (Assertion.Holds r) xs := by
  induction xs with
  | nil => exact ⟨fun _ => .nil,fun _ => ⟨[],.nil⟩⟩
  | cons a xs ih =>
    constructor
    · rintro ⟨_,hist⟩
      cases hist with
      | cons run seen tail => exact .cons ⟨_,run,seen⟩ (ih.mp ⟨_,tail⟩)
    intro ok
    cases ok with
    | cons first more =>
      obtain ⟨_,run,seen⟩ := first
      obtain ⟨_,tail⟩ := ih.mpr more
      exact ⟨_,.cons run seen tail⟩

end JsProof.Test262.StringMethod.HomeFlow
