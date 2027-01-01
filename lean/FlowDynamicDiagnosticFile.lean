import FlowDynamicActiveGraph
import Test262DynamicDiagnostic

/-!
A host refusal is an explicit message about an already issued request.
The nested witness quantifies over every arrival permutation, preserving
the common namespace and the two independent rejection identities.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.DynamicDiagnosticComposition
open Modules (File)

open DynamicActive (ready missingExpr layered settledOne empty resolved refused)
open DynamicActiveComposition

inductive Outcome (source : File) : DynamicDiagnostic.Kind → DynamicSyntax.Expr → List File → Prop where
  | empty {tail} :
    Prepared .onlyEmpty (ready (missingExpr tail)).requests [empty] →
    Finishes (missingExpr tail) [empty] (settledOne empty) →
    (settledOne empty).lookup 0 = some (.settled (.rejected (.object 1))) →
    (settledOne empty).unhandled = [0] →
    Outcome source .empty (missingExpr tail) []
  | nested {text x y z dep} :
    Modules.Parse.ascii text = some dep.name →
    Available source dep →
    Prepared (.file dep.name) (ready (layered text x y z)).requests
      [resolved,refused 1,refused 2] →
    (∀ arrivals, List.Perm arrivals [resolved,refused 1,refused 2] →
      ∃ t, Finishes (layered text x y z) arrivals t ∧ DynamicTiming.Settled t) →
    Outcome source .nested (layered text x y z) [dep]

def Pass (kind : DynamicDiagnostic.Kind) (strict : Bool) (files : List File) : Prop :=
  ∃ source deps p, files = source :: deps ∧ Entered strict source.source p ∧
    Outcome source kind p.expr deps

variable {kind : DynamicDiagnostic.Kind} {strict : Bool} {files : List File}

theorem outcome_iff {source : File} {e : DynamicSyntax.Expr} {deps : List File} :
    Outcome source kind e deps ↔ DynamicDiagnostic.Outcome source kind e deps := by
  constructor
  · intro h
    cases h with
    | empty sent done first list =>
      exact .empty (prepared_iff.mp sent) (finishes_iff.mp done) first list
    | nested name graph sent schedules =>
      refine .nested name (available_iff.mp graph) (prepared_iff.mp sent) ?_
      intro msgs perm
      obtain ⟨t,finish,seen⟩ := schedules msgs perm
      exact ⟨t,finishes_iff.mp finish,seen⟩
  · intro h
    cases h with
    | empty sent done first list =>
      exact .empty (prepared_iff.mpr sent) (finishes_iff.mpr done) first list
    | nested name graph sent schedules =>
      refine .nested name (available_iff.mpr graph) (prepared_iff.mpr sent) ?_
      intro msgs perm
      obtain ⟨t,finish,seen⟩ := schedules msgs perm
      exact ⟨t,finishes_iff.mpr finish,seen⟩

theorem pass_iff : Pass kind strict files ↔ DynamicDiagnostic.Pass kind strict files :=
  ⟨fun ⟨_,_,_,eq,run,h⟩ => ⟨_,_,_,eq,entered_iff.mp run,outcome_iff.mp h⟩,
   fun ⟨_,_,_,eq,run,h⟩ => ⟨_,_,_,eq,entered_iff.mpr run,outcome_iff.mpr h⟩⟩

theorem sound (h : DynamicDiagnostic.check kind strict files = true) :
    Pass kind strict files := pass_iff.mpr (DynamicDiagnostic.sound h)

theorem both (h : DynamicDiagnostic.check kind true files = true) :
    ∀ strict, Pass kind strict files := fun strict => pass_iff.mpr (DynamicDiagnostic.both h strict)

end JsProof.Test262.DynamicDiagnosticComposition
