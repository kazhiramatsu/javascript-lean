import FlowClassSearchStep
import Test262ArraySearchPower

/-! Whole files, with the same engine-specific power hypothesis and the
    same token provenance as the original transformed search programs. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SearchScripts.SearchFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed)
open Flow.Linear.Commands (receipt)
open Objects.ArraySearch (Request Offset truncate)

open Objects.Compound.Power (ExactAt)

def Executed (h : Realm) (ss : List Statement) (t : Realm) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (Flow.Series.compile command ss) h)
    (Flow.VM.start (.done ()) t)

theorem append {h left right t} : Executed h (left ++ right) t ↔
    ∃ mid, Executed h left mid ∧ Executed mid right t :=
  Flow.Series.trace_append

theorem executed_iff {h ss t} : Executed h ss t ↔ Sequence h ss t :=
  (Flow.Linear.Commands.series_trace (walk := execute) command_effect
    (fun _ => rfl) (fun _ _ _ => rfl) ss).trans (execute_iff h ss t)

def Checked (ss : List Statement) : Prop :=
  ss.any usesSearch = true ∧ ss.any asserts = true ∧ ∃ t, Executed initial ss t

theorem checked_iff {ss} : Checked ss ↔ Completes ss := by
  constructor
  · rintro ⟨used,tested,t,ran⟩
    exact ⟨used,tested,t,executed_iff.mp ran⟩
  · rintro ⟨used,tested,t,ran⟩
    exact ⟨used,tested,t,executed_iff.mpr ran⟩

def Pass (uses : List Power.Offset) (strict : Bool) (effective : String) : Prop :=
  ∃ ts ps ss, LexedWith lexAll strict effective ts ∧
    ps.flatMap Power.Piece.input = ts.map Lex.Token.kind ∧
    Power.calls ps = uses ∧
    ∀ f, (uses ≠ [] → ExactAt f 2 32) →
      Power.Reduced f ps ∧ Parser.statements ts.length (ps.flatMap Power.Piece.output) = some ss ∧
      ss ≠ [] ∧ Checked ss

theorem pass_iff {uses strict effective} :
    Pass uses strict effective ↔ Power.Pass uses strict effective := by
  constructor
  · rintro ⟨ts,ps,ss,lexed,restored,calls,all⟩
    refine ⟨ts,ps,ss,lexed,restored,calls,fun f exactAt => ?_⟩
    obtain ⟨reduced,parsed,ne,ran⟩ := all f exactAt
    exact ⟨reduced,parsed,ne,checked_iff.mp ran⟩
  · rintro ⟨ts,ps,ss,lexed,restored,calls,all⟩
    refine ⟨ts,ps,ss,lexed,restored,calls,fun f exactAt => ?_⟩
    obtain ⟨reduced,parsed,ne,ran⟩ := all f exactAt
    exact ⟨reduced,parsed,ne,checked_iff.mpr ran⟩

end JsProof.Test262.SearchScripts.SearchFlow
