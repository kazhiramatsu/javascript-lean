import FlowClassStringFallbackFinish

/-! The VM admits exactly the original parsed scripts and final states. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringLocaleFallback.FallbackFlow
open Flow (Runs)
open Flow.Linear (machine)
open StringCaseFallback.FallbackFlow (plain localized_iff locale_threw verify prepared_locale value_iff caught_iff Execution execution_iff)

theorem finished_iff {p : Program} {h ms goal z} :
    Runs machine (verify true (plain p) ms goal) h () z ↔ Finished p h ms goal z := by
  cases goal with
  | value =>
    rw [value_iff]
    constructor
    · rintro ⟨_,_,one,test,two,size,eq⟩
      exact .value (localized_iff.mp one) test (localized_iff.mp two) size eq
    intro ok
    cases ok with
    | value one test two size eq =>
      exact ⟨_,_,localized_iff.mpr one,test,localized_iff.mpr two,size,eq⟩
  | caught =>
    rw [caught_iff]
    constructor
    · rintro ⟨abrupt,unchanged,bound,test,free⟩
      exact .caught (locale_threw.mp abrupt) unchanged bound test free
    intro ok
    cases ok with
    | caught abrupt unchanged bound test free =>
      exact ⟨locale_threw.mpr abrupt,unchanged,bound,test,free⟩

def Complete (p : Program) := Execution true (plain p)

theorem complete_iff {p} : Complete p ↔ Verified p := by
  rw [Complete,execution_iff]
  constructor
  · rintro ⟨h,ms,z,init,done⟩
    exact ⟨StringLocale.listed _,h,ms,z,prepared_locale.mp init,finished_iff.mp done⟩
  rintro ⟨_,h,ms,z,init,done⟩
  exact ⟨h,ms,z,prepared_locale.mpr init,finished_iff.mpr done⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (StringLiteralScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringLocaleFallback.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringLocaleFallback.FallbackFlow
