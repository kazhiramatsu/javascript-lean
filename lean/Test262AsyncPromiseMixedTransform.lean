import Test262AsyncPromiseMixedArithmetic

/-!
Instantiate only the selected callback. Missing handlers propagate the outcome. Cleanup receives zero arguments. Normal cleanup uses PromiseMethod's full intermediate promise and adoption machinery.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseMixed
open PromiseMethod (World Pair Handler Link Segment)
open Async (Outcome bind_some)

def Body.handler (body : Body) (seed : Seed) (v : Async.Value) : Option Handler := do
  let expr ← expression seed v body.expr
  return .callback [.exit body.throws expr]

def compile (rule : Rule) (r : Outcome) : Option Link := do
  match rule.reaction with
  | .cleanup body => return .cleanup (← body.handler rule.seed Async.undef)
  | .thenPair yes no =>
    let chosen := if r.isRejection then no else yes
    let some body := chosen | return .thenPair .absent .absent
    let h ← body.handler rule.seed (PromiseMethod.value r)
    return if r.isRejection then .thenPair .absent h else .thenPair h .absent

def invoke (rule : Rule) (w : World) (cap : Pair) (r : Outcome) : Option World := do
  PromiseMethod.reaction w cap r (← compile rule r)

theorem invoke_segment {rule : Rule} {s t : World} {cap : Pair} {r : Outcome}
    (ok : invoke rule s cap r = some t) : Segment s t := by
  unfold invoke at ok
  obtain ⟨_,_,h⟩ := bind_some ok
  exact Segment.reaction h

def recorded (w : World) (cap : Pair) (r : Outcome) (argc : Nat) :=
  (w.log (.handler cap.dest r)).log (.argumentCount argc)

theorem skipped_rejection (seed : Seed) (yes : Option Body) (w : World) (cap : Pair)
    (v : Async.Value) :
    let r := Outcome.rejected v
    invoke ⟨seed,.thenPair yes none⟩ w cap r = (w.log (.handler cap.dest r)).attempt cap r := rfl

theorem recovery (seed : Seed) (w : World) (cap : Pair) (v : Async.Value) :
    let r := Outcome.rejected v
    invoke ⟨seed,.thenPair none (some ⟨false,.argument⟩)⟩ w cap r =
      (recorded w cap r 1).attempt cap (.fulfilled v) := rfl

theorem throw_parameter (seed : Seed) (w : World) (cap : Pair) (v : Async.Value)
    (no : Option Body) :
    let r := Outcome.fulfilled v
    invoke ⟨seed,.thenPair (some ⟨true,.argument⟩) no⟩ w cap r =
      (recorded w cap r 1).attempt cap (.rejected v) := rfl

theorem throw_cleanup_parameter (seed : Seed) (w : World) (cap : Pair) (r : Outcome) :
    invoke ⟨seed,.cleanup ⟨true,.argument⟩⟩ w cap r =
      (recorded w cap r 0).attempt cap (.rejected Async.undef) := rfl

theorem normal_cleanup_parameter (seed : Seed) (w : World) (cap : Pair) (r : Outcome) :
    invoke ⟨seed,.cleanup ⟨false,.argument⟩⟩ w cap r =
      PromiseMethod.cleaned (recorded w cap r 0) cap r Async.unitResult := rfl

end JsProof.Test262.AsyncPromiseMixed
