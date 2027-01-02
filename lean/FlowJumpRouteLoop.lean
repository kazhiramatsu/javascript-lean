import FlowJumpRoute

/-!
The labelled loop receives only labels belonging to that loop.
The surrounding block may start a nested statement with an empty set.
Constant tests give both pre-tested and post-tested finite loops.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.JumpRoute
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open TryFlowComposition (Block Implements)
variable {S V : Type} {s t : S} {r u : TryFlow.Result V} {x : Block S V}
  {a : TryFlow.Action S V} {ls : List String} {name : String}

open TryLoopComposition (Actions Models pump pump_eq)

def simple (condition : Bool) (body : Block S V) (ls : List String) : Actions S V :=
  ⟨.done condition,adapt ls body,.done ()⟩

def loop (condition : Bool) (a : TryFlow.Action S V) (ls : List String) : TryLoop.Loop S V :=
  ⟨fun _ => some condition,TryLoop.adapt ls a,some⟩

theorem simple_eq (ok : Implements x a) (condition : Bool) (ls : List String) :
    Models (simple condition x ls) (loop condition a ls) :=
  ⟨fun _ => rfl,adapt_eq ok ls,fun _ => rfl⟩

def constant (condition : Bool) (body : Block S V) (fuel : Nat) (pre : Bool)
    (previous : V) : Item S V :=
  fun ls => pump (simple condition body ls) fuel pre previous

theorem constant_eq (ok : Implements x a) (condition fuel pre previous ls) :
    Implements (constant condition x fuel pre previous ls)
      ((loop condition a ls).run fuel pre previous) :=
  pump_eq (simple_eq ok condition ls) fuel pre previous

theorem constant_iff (ok : Implements x a) {condition fuel pre previous} :
    Trace (constant condition x fuel pre previous ls) s r t ↔
      ∃ n, n ≤ fuel ∧ TryLoop.Trace (loop condition a ls) n pre previous s (r,t) := by
  rw [Trace,trace_iff,constant_eq ok,TryLoop.run_iff]

theorem label_run (ok : Implements x a) (condition fuel pre prev name ls) :
    Implements (label name (constant condition x fuel pre prev) ls)
      (TryFlow.withLabel name
        (fun labels => (loop condition a labels).run fuel pre prev) ls) :=
  label_eq (constant_eq ok condition fuel pre prev) name ls

end JsProof.Test262.JumpRoute
