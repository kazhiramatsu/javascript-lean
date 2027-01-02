import FlowClassStringSplitProbeSeries

/-! Only the initial call evaluates the receiver and borrows the
    method. Subsequent calls retain the same receiver reference. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringSplitProbe.ProbeFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine expectTrue Confirms effect_of_implements)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Commands (receipt)
open Values (Text Datum)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
open StringCalls.ArgumentFlow (input input_effect args_effect asText)
open StringSplit (splitFn splitKey Created)
open StringSplit.SplitFlow (load load_effect lookup_iff setup collect)

open StringSplit.SplitFlow (prepare prepare_effect borrow_iff)

def program (p : Program) : Code (List ObjectId) :=
  (input p.receiver).bind fun r =>
    (prepare r p.target).bind fun _ => series r [] (p.first :: p.more)

def Complete (p : Program) : Prop :=
  ∃ ids t, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (program p) StringSplit.initial) (Flow.VM.start (.done ids) t)

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨ids,t,ran⟩
    rw [Flow.VM.execution_iff,program,Flow.Linear.joined] at ran
    obtain ⟨r,u,base,last⟩ := ran
    obtain ⟨_,w,borrow,rest⟩ := Runs.bind_iff.mp last
    exact ⟨r,u,w,t,(input_effect ..).symm.trans base,
      borrow_iff.mp ((Flow.Linear.Commands.exact_run (prepare_effect ..)).mp borrow),
      trace_iff.mp ⟨ids,Flow.VM.execution_iff.mpr rest⟩⟩
  rintro ⟨r,u,w,t,base,borrow,rest⟩
  obtain ⟨ids,done⟩ := trace_iff.mpr rest
  exact ⟨ids,t,Flow.VM.execution_iff.mpr (Flow.Linear.joined.mpr
    ⟨r,u,(input_effect ..).trans base,.bind ((Flow.Linear.Commands.exact_run
      (prepare_effect ..)).mpr (borrow_iff.mpr borrow)) (Flow.VM.execution_iff.mp done)⟩)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewNumericScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringSplitProbe.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringSplitProbe.ProbeFlow
