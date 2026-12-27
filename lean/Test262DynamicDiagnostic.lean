import Test262DynamicRefusal

/-!
Diagnostic only. A true result certifies the specified unhandled rejection pattern under the stated host policy. It gives no clean host acceptance. Both alternatives first prove normal Script evaluation and actual submission of the requests.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicDiagnostic
open DynamicActive
open Modules (File)

inductive Kind where
  | empty
  | nested
  deriving Repr

def shape (kind : Kind) (source : File) (expr : DynamicSyntax.Expr) (deps : List File) : Bool :=
  match kind,expr,deps with
  | .empty,.literal text _,[] => text.isEmpty
  | .nested,.nested (.nested (.literal text _) _) _,[dep] =>
    decide (Modules.Parse.ascii text = some dep.name) && target source dep
  | _,_,_ => false

def check (kind : Kind) (strict : Bool) : List File → Bool
  | [] => false
  | source :: deps =>
    match Read.decode source.source with
    | some p => p.allowed strict && shape kind source p.expr deps
    | none => false

inductive Outcome (source : File) : Kind → DynamicSyntax.Expr → List File → Prop where
  | empty {tail} :
    prepare .onlyEmpty (ready (missingExpr tail)).requests = some [empty] →
    Finishes (missingExpr tail) [empty] (settledOne empty) →
    (settledOne empty).lookup 0 = some (.settled (.rejected (.object 1))) →
    (settledOne empty).unhandled = [0] →
    Outcome source .empty (missingExpr tail) []
  | nested {text x y z dep} :
    Modules.Parse.ascii text = some dep.name →
    Available source dep →
    prepare (.file dep.name) (ready (layered text x y z)).requests =
      some [resolved,refused 1,refused 2] →
    (∀ arrivals, List.Perm arrivals [resolved,refused 1,refused 2] →
      ∃ t, Finishes (layered text x y z) arrivals t ∧ DynamicTiming.Settled t) →
    Outcome source .nested (layered text x y z) [dep]

theorem confirmed {kind source expr deps} (ok : shape kind source expr deps = true) :
    Outcome source kind expr deps := by
  match kind,expr,deps with
  | .empty,.literal text tail,[] =>
    cases text with
    | nil => exact .empty (prepared_empty _) (one [] tail empty rfl).1 rfl rfl
    | cons => cases ok
  | .nested,.nested (.nested (.literal text x) y) z,[dep] =>
    rw [shape,Bool.and_eq_true] at ok
    have same := of_decide_eq_true ok.1
    exact .nested same (available ok.2) (prepared_layers same x y z)
      (fun _ h => DynamicTiming.complete text x y z h)
  | .empty,.nested ..,_ | .empty,.literal ..,_ :: _ =>
    cases ok
  | .nested,.literal ..,_ | .nested,.nested (.literal ..) _,_ |
    .nested,.nested (.nested (.nested ..) _) _,_ |
    .nested,.nested (.nested (.literal ..) _) _,[] |
    .nested,.nested (.nested (.literal ..) _) _,_ :: _ :: _ =>
    cases ok

def Pass (kind : Kind) (strict : Bool) (files : List File) : Prop :=
  ∃ source deps p, files = source :: deps ∧ Entered strict source.source p ∧
    Outcome source kind p.expr deps

theorem casesOf {kind strict files} (h : check kind strict files = true) :
    ∃ source deps p, files = source :: deps ∧ Read.decode source.source = some p ∧
      p.allowed strict = true ∧ shape kind source p.expr deps = true := by
  cases files with
  | nil => cases h
  | cons source deps =>
    rw [check] at h
    cases read : Read.decode source.source with
    | none => rw [read] at h; cases h
    | some p =>
      rw [read] at h
      change (_ && _) = true at h
      rw [Bool.and_eq_true] at h
      exact ⟨source,deps,p,rfl,read,h⟩

theorem sound {kind strict files} (h : check kind strict files = true) :
    Pass kind strict files := by
  obtain ⟨source,deps,p,rfl,read,allowed,format⟩ := casesOf h
  exact ⟨source,deps,p,rfl,entered strict read allowed,confirmed format⟩

theorem both {kind files} (h : check kind true files = true) :
    ∀ strict, Pass kind strict files := by
  intro strict
  obtain ⟨source,deps,p,rfl,read,allowed,format⟩ := casesOf h
  exact ⟨source,deps,p,rfl,entered strict read (allowed_sloppy allowed strict),confirmed format⟩

end JsProof.Test262.DynamicDiagnostic
