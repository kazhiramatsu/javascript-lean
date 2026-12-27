import Test262AsyncFromSyncAdapterLaws

/-!
ECMA-262 (2025) yield* and §§27.6.3.7–10. This layer handles sequential
requests over a sync iterator. A return completion of yield* bypasses the
normal return-expression await. The initially unstarted and the completed
cases do not execute the body on either throw or return. Supported outer
return arguments are ordinary values, never promises or thenables.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncFromSync
inductive Phase where
  | suspendedStart
  | suspendedYield
  | completed
  deriving Repr, DecidableEq

structure Generator where
  iter : Iterator
  returning : Bool := false
  resumeNext : Option Method := none
  deriving Repr, DecidableEq, Lean.ToExpr

def Generator.iterator (g : Generator) : Phase → Iterator
  | .suspendedYield => {g.iter with next := g.resumeNext.getD g.iter.next}
  | _ => g.iter

def Request.forward (r : Request) : Request := ⟨r.op,some r.value⟩

def advanceBody (returning : Bool) (op : Op) : Result → Step
  | .reject e => ⟨[],.reject e⟩
  | .item v false => ⟨[],.item v false⟩
  | .item v true =>
    match op with
    | .leave => ⟨[],.item v true⟩
    | _ => if returning then ⟨[.pause (.returnBody v)],.item v true⟩
      else ⟨[],.item .undef true⟩

/-- The operand of yield* has already been evaluated to a sync iterator.
    A leave request is first unwrapped by AsyncGeneratorUnwrapYieldResumption.
    Each adapter result is then awaited, including an immediate rejection. -/
def delegate (g : Generator) (phase : Phase) (q : Request) : Step :=
  let pre := match phase, q.op with
    | .suspendedStart, _ => [Event.get Op.next]
    | .suspendedYield, .leave => [Event.pause (.returnArgument q.value)]
    | _, _ => []
  let a := adapter (g.iterator phase) q.forward
  (advanceBody g.returning q.op a.result).prepend
    (pre ++ a.events ++ [.pause (.adapter a.result)])

def terminal (q : Request) : Step :=
  match q.op with
  | .next => ⟨[],.item .undef true⟩
  | .leave => ⟨[.pause (.returnArgument q.value)],.item q.value true⟩
  | .raise => ⟨[],.reject q.value⟩

def advance (g : Generator) (p : Phase) (q : Request) : Step :=
  match p, q.op with
  | .suspendedStart, .next | .suspendedYield, _ => delegate g p q
  | _, _ => terminal q

def Result.phase : Result → Phase
  | .item _ false => .suspendedYield
  | _ => .completed

variable (g : Generator) (q : Request) (p : Phase)

theorem delegated_request :
    let s := adapter (g.iterator p) q.forward
    let step := delegate g p q
    let body := advanceBody g.returning q.op s.result
    step.result = body.result ∧
    ∃ initial, step.events = initial ++ s.events ++ [.pause (.adapter s.result)] ++ body.events := by
  exact ⟨rfl,_,rfl⟩

theorem rejected (e : Payload)
    (h : (adapter (g.iterator p) q.forward).result = .reject e) :
    (delegate g p q).result = .reject e ∧
    (delegate g p q).result.phase = .completed := by
  rw [(delegated_request g q p).1,h]
  exact ⟨rfl,rfl⟩

theorem yielded (v : Payload)
    (h : (adapter (g.iterator p) q.forward).result = .item v false) :
    (delegate g p q).result = .item v false ∧
    (delegate g p q).result.phase = .suspendedYield := by
  rw [(delegated_request g q p).1,h]
  exact ⟨rfl,rfl⟩

theorem return_precedes (arg : Option Payload) :
    let req := Request.mk .leave arg
    let out := adapter (g.iterator .suspendedYield) req.forward
    (advance g .suspendedYield req).events =
      [.pause (.returnArgument req.value)] ++ out.events ++ [.pause (.adapter out.result)] := by
  dsimp only
  change (_ ++ (advanceBody g.returning .leave
    (adapter (g.iterator .suspendedYield) (Request.mk .leave arg).forward).result).events) = _
  have h : ∀ a, (advanceBody g.returning .leave a).events = [] := by
    intro a; cases a with
    | item v d => cases d <;> rfl
    | reject => rfl
  rw [h,List.append_nil]

theorem delegated_done (v : Payload)
    (h : (adapter (g.iterator p) q.forward).result = .item v true) :
    (delegate g p q).result =
      .item (if q.op = .leave ∨ g.returning then v else .undef) true ∧
    (delegate g p q).result.phase = .completed := by
  rw [(delegated_request g q p).1,h]
  cases q.op <;> cases g.returning <;> exact ⟨rfl,rfl⟩

theorem final_next : advance g .completed ⟨.next,none⟩ = ⟨[],.item .undef true⟩ := rfl

theorem terminal_stable :
    advance g .completed q = terminal q ∧
    (advance g .completed q).result.phase = .completed := by
  cases q with | mk op arg => cases op <;> exact ⟨rfl,rfl⟩

theorem rejection_then_next
    (e : Payload) (h : (advance g p q).result = .reject e) :
    advance g (advance g p q).result.phase ⟨.next,none⟩ = ⟨[],.item .undef true⟩ := by
  rw [h];rfl

theorem return_then_next
    (v : Payload) (h : (advance g p q).result = .item v true) :
    advance g (advance g p q).result.phase ⟨.next,none⟩ = ⟨[],.item .undef true⟩ := by
  rw [h];rfl

end JsProof.Test262.AsyncFromSync
