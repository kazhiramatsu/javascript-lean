import FlowEvalPreflightExecute

/-!
The four non-definable-function cases retain their own divergence
classification. Partial publication of any of the checked names is
incompatible with the statement-level trace, even when the host
correctly reports a TypeError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalPreflightComposition
open Flow.Linear
open GeneratorMeta (V key num str)
open Objects (Object Descriptor)
open EvalPreflight (Scope Body Shell Destination Verdict ErrorKind Scenario State)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store declare declare_eq)
variable {s t u : State} {g h : Object} {caller direct strict : Bool} {sc : Scope} {p : Scenario}
  {d : Destination} {error : ErrorKind} {b : Body} {c : EvalResult.Completion} {v : V}


open GeneratorMeta (unpack)

theorem failed_effect (hit : Trace (run caller p) (initial p.shell) (s,c,t) {t with globalObj := g})
    (failed : p.expect caller = error.verdict) :
    t.globalObj = s.globalObj ∧ t.outer = s.outer ∧ t.creation = s.creation ∧
      ∃ i, c = .thrown (.object i) ∧ s.world.heap.node i = none ∧
        t.world.heap.node i = some error.instanceObject :=
  (complete.mp hit).no_declarations failed

theorem installed_effect (hit : Trace (run caller p) (initial p.shell) (s,c,t) {t with globalObj := g})
    (ready : p.expect caller = .ready d) :
    c = (if p.body.directive then .normal (str "use strict") else .empty) ∧
    t.outer = s.outer ∧ t.creation = some (d,"x",.undef) ∧
    (d = .privateEval → t.globalObj = s.globalObj) ∧
    (d = .global → t.globalObj.own (key "x") = some (.fresh .undef) ∧
      ∀ k, k ≠ key "x" → t.globalObj.own k = s.globalObj.own k) :=
  (complete.mp hit).installed ready

theorem untouched {kind} (sh : p.shell = .untouched kind)
    (hit : Trace (run caller p) (initial p.shell) (s,c,t) {t with globalObj := g}) :
    g = EvalPreflight.realm ∧ t.creation = none ∧ t.globalObj = g ∧
      ∃ i, c = .thrown (.object i) ∧ s.world.heap.node i = none ∧
        t.world.heap.node i = some ErrorKind.typeError.instanceObject := by
  have w := complete.mp hit
  have atEntry := w.entered
  rw [sh] at atEntry
  cases atEntry
  have reason : p.expect caller = ErrorKind.typeError.verdict := by
    rw [Scenario.expect,sh];rfl
  obtain ⟨same,_,created,i,ex,fresh,instanceObj⟩ := w.no_declarations reason
  have observed := w.checked
  rw [EvalPreflight.observe,sh,ex] at observed
  obtain ⟨_,_,observed⟩ := unpack observed
  obtain ⟨_,_,observed⟩ := unpack observed
  obtain ⟨_,_,observed⟩ := unpack observed
  obtain ⟨_,_,observed⟩ := unpack observed
  obtain ⟨_,_,observed⟩ := unpack observed
  cases route : p.call.direct <;> rw [route] at observed
  · obtain ⟨_,_,observed⟩ := unpack observed
    obtain ⟨_,_,observed⟩ := unpack observed
    cases observed
    exact ⟨same,created,rfl,_,ex,fresh,instanceObj⟩
  · obtain ⟨_,_,observed⟩ := unpack observed
    cases observed
    exact ⟨same,created,rfl,_,ex,fresh,instanceObj⟩

theorem incompatible {kind} (sh : p.shell = .untouched kind)
    (published : g.own (key "shouldNotBeDefined") ≠ none ∨
      g.own (key "shouldNotBeDefined1") ≠ none ∨ g.own (key "shouldNotBeDefined2") ≠ none) :
    ¬ Trace (run caller p) (initial p.shell) (s,c,t) {t with globalObj := g} := by
  intro hit
  have eq := (untouched sh hit).1
  rw [eq] at published
  rcases published with yes|yes|yes <;> exact yes rfl

end JsProof.Test262.EvalPreflightComposition
