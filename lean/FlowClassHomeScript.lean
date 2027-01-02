import FlowClassHomeTrace

/-! Direct and borrowed String methods with the ordinary source reader. -/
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

def Complete (p : Program) :=
  p.tests.isEmpty = false ∧ ∃ log, ∀ i, Trace p.alias i p.tests log

theorem complete_iff : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨ne,log,run⟩
    exact ⟨ne,fun node value => linked node value p.alias,visits.mp ⟨log,trace_iff.mp (run 0)⟩⟩
  rintro ⟨ne,_,seen⟩
  obtain ⟨log,history⟩ := visits.mpr seen
  exact ⟨ne,log,fun _ => trace_iff.mpr history⟩

theorem checked_iff : check p = true ↔ Complete p := by
  rw [complete_iff]
  refine ⟨verified,?_⟩
  rintro ⟨nonempty,_,seen⟩
  rw [check,nonempty]
  have passed : ∀ {xs}, BigIntMethod.Visits (Assertion.Holds p.alias) xs →
      xs.all (Assertion.check p.alias) = true := by
    intro xs all
    induction all with
    | nil => rfl
    | cons first _ rest => rw [List.all_cons,check_iff.mpr first,rest];rfl
  exact passed seen

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewNumericScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringMethod.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringMethod.HomeFlow
