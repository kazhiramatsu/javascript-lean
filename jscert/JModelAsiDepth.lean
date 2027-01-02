import JModelAsiDispatch

/-!
Every finite-depth term evaluation can be replayed on the request VM,
and any finite VM result has a sufficient depth. Calls can re-enter
the same term with a different environment or heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.AsiCall
open Test262 Test262.Asi.Call
open GeneratorMeta (V num key)
open Flow (Plan)
theorem argument_effect (exec : Asi.Call.Eval) (env : Env) (v : V) (arg : Option Term)
    (s : Memory) :
    RequestLayer.run (answers exec) (arguments env v arg) s = (match arg with
      | none => Asi.Call.invoke exec s v none
      | some e => (exec e env s).bind fun r => Asi.Call.invoke exec r.2 v (some r.1)) := by
  cases arg with
  | none => exact invoked ..
  | some e =>
    rw [arguments,RequestLayer.sequence,asked]
    dsimp only
    cases exec e env s with
    | none => rfl
    | some r => exact invoked ..

theorem instruction_eq (exec : Asi.Call.Eval) (env : Env) (term : Term) (s : Memory) :
    RequestLayer.run (answers exec) (instruction env term) s = Asi.Call.next exec term env s := by
  cases term with
  | record x e =>
    rw [instruction,RequestLayer.sequence,asked,Asi.Call.next]
    cases exec e env s with
    | none => rfl
    | some r => cases r; rfl
  | field base x =>
    rw [instruction,RequestLayer.sequence,asked,Asi.Call.next]
    cases exec base env s with
    | none => rfl
    | some pair =>
      obtain ⟨v,t⟩ := pair
      dsimp only [Bind.bind,Option.bind]
      rw [RequestLayer.atomic]
  | arithmetic mul left right =>
    rw [instruction,RequestLayer.sequence,asked,Asi.Call.next]
    cases exec left env s with
    | none => rfl
    | some pair =>
      obtain ⟨v,t⟩ := pair
      dsimp only [Bind.bind,Option.bind]
      rw [RequestLayer.sequence,asked]
      cases exec right env t with
      | none => rfl
      | some pair =>
        obtain ⟨x,u⟩ := pair
        dsimp only [Bind.bind,Option.bind]
        rw [RequestLayer.atomic]
  | invoke head arg =>
    rw [instruction,RequestLayer.sequence,asked,Asi.Call.next]
    cases exec head env s with
    | none => rfl
    | some pair =>
      obtain ⟨v,t⟩ := pair
      cases arg with
      | none => exact invoked ..
      | some e =>
        dsimp only [Bind.bind,Option.bind]
        rw [argument_effect]
        rfl
  | _ => simp only [instruction,RequestLayer.atomic,Asi.Call.next]

def chain (n : Nat) := answers (Asi.Call.eval n)

theorem implementation : RequestLayer.Implements expand chain where
  zero := fun _ _ => rfl
  step := fun n q s => (instruction_eq (Asi.Call.eval n) q.2 q.1 s).symm
  stable := fun h q s r t => Asi.Call.stable h q.1 q.2 s (r,t)

variable {s t : Memory} {v : V} {e : Term} {env : Env}

theorem evaluated :
    Flow.Runs machine (ask e env) s v t ↔ Evaluates e env s (v,t) :=
  implementation.iff

theorem trace :
    Flow.VM.Trace expand (Flow.VM.start (ask e env) s) (Flow.VM.start (.done v) t) ↔
      Evaluates e env s (v,t) :=
  implementation.trace

end JsProof.JSCert.Registered.AsiCall
