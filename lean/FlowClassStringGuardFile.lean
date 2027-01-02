import FlowClassStringGuardCall
import FlowSeries

/-! Every assertion runs from the preceding assertion's terminal heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringGuard.GuardFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms Cell)
open StringScripts (World)
open StringScripts.StringFlow (V Code fire fires)
open StringRegExp (Realm)
open PrimitiveHome (key)

def Chain (m : Method) (r : Realm) (xs : List (List Arg)) : Prop :=
  ∃ t, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.Series.compile (invoke m) xs) r) (Flow.VM.start (.done ()) t)

theorem steps_iff {m r xs} :
    (∃ t, Runs machine (Flow.Series.compile (invoke m) xs) r () t) ↔ Attempts m r xs := by
  induction xs generalizing r with
  | nil => exact ⟨fun _ => .done,fun _ => ⟨r,.done⟩⟩
  | cons x xs ih =>
    constructor
    · rintro ⟨t,exec⟩
      obtain ⟨s,one,tail⟩ := Flow.Series.cons.mp exec
      obtain ⟨found,_,evaluated,error⟩ := invoke_iff.mp one
      exact .next found evaluated error (ih.mp ⟨t,tail⟩)
    intro all
    cases all with
    | next found done stop later =>
      obtain ⟨t,tail⟩ := ih.mpr later
      exact ⟨t,Flow.Series.cons.mpr ⟨_,invoke_iff.mpr ⟨found,_,done,stop⟩,tail⟩⟩

def Complete (p : Program) := Chain p.method (initial p.method) (p.first :: p.rest)

theorem complete_iff {p} : Complete p ↔ Verified p := by
  refine Iff.trans ?_ steps_iff
  exact ⟨fun ⟨t,w⟩ => ⟨t,Flow.VM.execution_iff.mp w⟩,
    fun ⟨t,w⟩ => ⟨t,Flow.VM.execution_iff.mpr w⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (StringRegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringGuard.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringGuard.GuardFlow
