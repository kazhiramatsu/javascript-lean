import FlowDynamicDiagnosticFile
import FlowDynamicDormantFile
import FlowDynamicLeafFile

/-!
The same expression can be stored as a closure or actually executed.
For an executed diagnostic its returned promise is rejected in every
admissible delivery order. The same file list cannot simultaneously
qualify as a successful single-leaf import.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.DynamicDiagnosticComposition
open Modules (File)

open DynamicActive (ready missingExpr layered settledOne empty resolved refused)
open DynamicActiveComposition

def notifications : DynamicDiagnostic.Kind → Nat
  | .empty => 1
  | .nested => 2

def Refused (kind : DynamicDiagnostic.Kind) (e : DynamicSyntax.Expr) : Prop :=
  ∃ policy replies, Prepared policy (ready e).requests replies ∧
    ∀ arrivals, List.Perm arrivals replies →
    ∃ last, Finishes e arrivals last ∧
      last.lookup (DynamicActive.schedule e {}).1 =
        some (.settled (.rejected (.object e.depth))) ∧
      last.unhandled.length = notifications kind

variable {kind : DynamicDiagnostic.Kind} {strict : Bool} {files : List File}

theorem Outcome.failure {source : File} {e : DynamicSyntax.Expr} {deps : List File}
    (h : Outcome source kind e deps) : Refused kind e := by
  cases h with
  | empty sent finish rejected recorded =>
    refine ⟨_,_,sent,?_⟩
    intro msgs perm
    cases List.perm_singleton.mp perm
    exact ⟨_,finish,rejected,congrArg List.length recorded⟩
  | nested _ _ sent schedules =>
    refine ⟨_,_,sent,?_⟩
    intro msgs perm
    obtain ⟨t,finish,seen⟩ := schedules msgs perm
    exact ⟨t,finish,seen.third,seen.count⟩

theorem Pass.effects (h : Pass kind strict files) :
    ∃ source deps p, files = source :: deps ∧ Entered strict source.source p ∧
      (p.snapshot strict).declarations.entered ≠ [] ∧
      (p.snapshot strict).batch.requests ≠ [] ∧ Refused kind p.expr := by
  obtain ⟨source,deps,p,eq,entry,outcome⟩ := h
  exact ⟨source,deps,p,eq,entry,entry.requested.1,entry.requested.2.1,outcome.failure⟩

theorem Pass.excludes_success (h : Pass kind strict files) :
    ¬ DynamicLeafComposition.Pass strict files := by
  obtain ⟨source,deps,p,rfl,script,bad⟩ := h
  rintro ⟨x,y,q,t,same,good⟩
  cases same
  obtain ⟨ts,_,tokens,read⟩ := script.sourceText
  obtain ⟨us,_,other,again⟩ := good.script.sourceText
  cases Option.some.inj (tokens.symm.trans other)
  cases Option.some.inj (read.symm.trans again)
  obtain ⟨text,tail,literal,_⟩ := good.request
  rw [literal] at bad
  cases bad

theorem distinguish {stored : DynamicDormant.Program} {source : File} {deps : List File}
    {e : DynamicSyntax.Expr} (saved : DynamicDormantComposition.Normal strict stored)
    (same : stored.body = .evaluation e) (failed : Outcome source kind e deps) :
    DynamicDormantComposition.Trace DynamicActive.ordinary (stored.code strict)
      (DynamicDormant.initial strict,{}) (stored.final strict,{}) ∧
    (stored.final strict).entered = [] ∧
    Flow.Runs Flow.Linear.machine (issue e) (stored.final strict,{})
      (DynamicActive.schedule e {}).1 (stored.final strict,ready e) ∧
    DynamicDormantComposition.Trace DynamicActive.ordinary
      (DynamicDormant.prelude strict stored.duplicate ++ [.evaluate stored.body])
      (DynamicDormant.initial strict,{})
      ({DynamicDormant.environment strict stored.duplicate with
        completion := some (.promise (DynamicActive.schedule e {}).1),
        entered := [.evaluation e]},ready e) ∧
    (ready e).requests ≠ [] ∧ Refused kind e := by
  have activated : Flow.Runs Flow.Linear.machine (issue e) (stored.final strict,{})
      (DynamicActive.schedule e {}).1 (stored.final strict,ready e) :=
    issue_iff.mpr ⟨rfl,DynamicActive.scheduled e {}⟩
  refine ⟨saved.run _ _,saved.dormant,activated,?_,(entered activated).1,failed.failure⟩
  rw [same,DynamicDormantComposition.direct]
  exact ⟨_,DynamicActive.scheduled e {},rfl⟩

end JsProof.Test262.DynamicDiagnosticComposition
