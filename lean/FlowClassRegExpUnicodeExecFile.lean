import FlowClassRegExpUnicodeProgram

/-! Pin the script to the prescribed edition, while keeping the
    operational equivalence available for either offset policy. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpUnicodeExec.ExecFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World getter wrapperPrototype)
open StringScripts.StringFlow (Code V fire fires allocate)
open Values (Text Datum)
open RegExpMatch.AccessFlow (load load_effect path_effect resolves)
open RegExpCursor (Context)
open RegExpUnicode (Edition)
variable {h t : World} {i : ObjectId} {book : Edition} {c : Context} {s : Text}

open RegExpCursor.CursorFlow (Trace launch launched)
open RegExpCursor (create)
variable {p : Program}

def Complete (p : Program) :=
  ∃ t, Trace initial (launch p.source (run .ecma2025 p)) t

theorem complete_iff : Complete p ↔ Verified p := by
  have step : Complete p ↔ ∃ t, Checked .ecma2025 (create p.source initial).1
      (create p.source initial).2 p t := exists_congr fun _ => launched.trans run_iff
  rw [step]
  unfold Verified
  cases create p.source initial; rfl

theorem complete_check : Complete p ↔ check p = true := by
  refine ⟨?_,fun ok => complete_iff.mpr (verified ok)⟩
  rintro ⟨t,trace⟩
  have ok := execute_iff.mp (launched.mp trace)
  unfold check
  generalize create p.source initial = pair at ok ⊢
  cases pair
  dsimp only at ok ⊢
  rw [ok];rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpUnicodeScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpUnicodeExec.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpUnicodeExec.ExecFlow
