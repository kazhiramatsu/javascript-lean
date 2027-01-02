import FlowTryIntegerProtect
import FlowSeries

/-!
Compute the condition and execute the protected write before
incrementing the exact integer counter. A surviving assertion failure
blocks the commit even when control returned through the normal path.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryIntegerComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open TryFlowComposition (Block Implements Handles)
open Values (Number Text)
open TryInteger (Effects Fault Guard Call)
variable {s t : World} {x : Number} {bad expected : Bool} {w : TryInteger.Write}
  {u : Effects} {r : TryFlow.Result Fault} {c : Call} {cs ds : List Call}

def commit (x : Number) (bad expected : Bool) : Query.Op TryInteger.Write :=
  (isolate {} (guarded x bad expected)).bind fun
    | (.normal (some .undef),e) => insist (decide (e.failed = 0)) (fetch e.writes.head? .done)
    | _ => .blocked "unexpected completion from constructor"

theorem commit_eq (x : Number) (bad expected : Bool) :
    Query.eval (commit x bad expected) = TryInteger.commit x bad expected := by
  rw [commit,Query.bind,Query.run,guarded_eq,TryInteger.commit]
  apply continue_eq
  rintro ⟨out,e⟩
  cases out with
  | normal slot =>
    cases slot with
    | some payload =>
      cases payload with
      | undef =>
        change Query.eval (insist _ (fetch e.writes.head? .done)) = _
        rw [Query.test,Query.read]
      | _ => rfl
    | none => rfl
  | _ => rfl

theorem commit_iff :
    Trace (commit x bad expected) () w () ↔
      ∃ e, Trace (guarded x bad expected) {} (.normal (some .undef)) e ∧
        e.failed = 0 ∧ e.writes = [w] := by
  rw [Trace,Query.trace,commit_eq,TryInteger.commit_iff]
  exact exists_congr fun _ => and_congr guarded_iff.symm Iff.rfl

def construct (c : Call) : Code World Unit :=
  (isolate () (precheck c.value)).bind fun (g,_) =>
    (isolate () (commit c.value g.throws c.expected)).bind fun (field,_) =>
      .read fun s => require (decide (s.i+1 ≤ 2^53))
        (.write (s.emit c.value g field) (.done ()))

theorem construct_eq (c : Call) (s : World) :
    store (construct c) s = TryInteger.construct c s := by
  rw [construct,store_bind,isolate_eq,Query.result,precheck_eq,TryInteger.construct]
  cases TryInteger.query c.value with
  | none => rfl
  | some g =>
    dsimp only [Option.map,Bind.bind,Option.bind]
    rw [store_bind,isolate_eq,Query.result,commit_eq]
    cases TryInteger.commit c.value g.throws c.expected with
    | none => rfl
    | some field =>
      dsimp only [Option.map,Bind.bind,Option.bind]
      change store (require _ _) s = _
      rw [store_require]; rfl

theorem construct_iff : Trace (construct c) s () t ↔ TryInteger.Constructed c s t := by
  rw [Trace,store_trace,construct_eq,TryInteger.construct_iff]

theorem descriptor (path : Trace (construct c) s () t)
    (message testMessage : Text) (prototype : Nat) :
    ∃ r, t.newest = r::s.newest ∧
      (r.field.instance message testMessage prototype).own (GeneratorMeta.key "value") =
      some (.data ((TryInteger.finalWrite c.value c.expected).value message testMessage)
        true true true) :=
  (construct_iff.mp path).descriptor message testMessage prototype

end JsProof.Test262.TryIntegerComposition
