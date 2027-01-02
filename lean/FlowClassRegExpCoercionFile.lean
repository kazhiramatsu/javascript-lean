import FlowClassRegExpCaught

/-! The VM path includes the harness binding, both constructor
    arguments, construction and observation. A throw skips every
    possible continuation of the normal return. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCoercion.CoerceFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open Values (Text Datum)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open RegExpMatch.AccessFlow (check_effect checked path path_effect resolves)
open StringScripts (World State proto)
open StringScripts.StringFlow (V Code OutcomeCode allocate body body_effect fire fires basic basic_effect)
open StringSplitOrder (Methods)
open StringSplitOrder.OrderFlow (literal literal_iff source source_iff)

open RegExpInvalid (harnessName)

def program (p : Program) (n : Nat) : Code Bool :=
  (RegExpMatch.AccessFlow.check harnessName).bind fun _ =>
    (construct p.call).bind fun
      | .throwValue e => caught n p.expected e
      | _ => .blocked "expected a thrown value"

def Complete (p : Program) : Prop :=
  ∃ n t, Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (program p n) (initial p.call))
    (Flow.VM.start (.done true) t)

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨n,t,path⟩
    obtain ⟨_,_,head,rest⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp path)
    obtain ⟨read,eq⟩ := (check_effect ..).run.mp head
    rw [eq] at rest
    obtain ⟨(_|_|e),u,ran,last⟩ := Runs.bind_iff.mp rest <;> try cases last
    obtain ⟨a,ready,hit⟩ := construct_iff.mp ran
    exact ⟨checked.mp read,a,e,u,ready,hit,bypass hit,(caught_iff.mp ⟨n,last⟩).1⟩
  rintro ⟨read,a,e,t,ready,hit,_,seen⟩
  obtain ⟨n,inspected⟩ := caught_iff.mpr ⟨seen,rfl⟩
  exact ⟨n,t,Flow.VM.execution_iff.mpr
    (.bind ((check_effect ..).run.mpr ⟨checked.mpr read,rfl⟩)
      (.bind (construct_iff.mpr ⟨a,ready,hit⟩) inspected))⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpUnicodeScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpCoercion.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpCoercion.CoerceFlow
