import Test262AsyncGeneratorDrainDelivery
import Test262AsyncReentryFlowRules

/-!
The smaller reentry client admits only next() behind the active
request. Its bulk close is the specialization of Drain that reaches
the end without stopping at any further return.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncGeneratorDrain
open Async (Outcome unitResult)

open AsyncGeneratorRequests (Record ended)
open AsyncGeneratorQueue (Response)
open AsyncReentry (Finish)

def nexts (requests : List Nat) := requests.map fun i => Request.next i Async.undef

theorem flush_next (requests : List Nat) :
    Drain (nexts requests) (requests.map fun i => (i,ended)) [] := by
  induction requests with
  | nil => exact .done
  | cons _ _ ih => exact .next ih

theorem close_commands {K : Type} (requests : List Nat) :
    commands (K := K) (requests.map fun i => (i,ended)) =
      requests.map (fun i => .settle i (.fulfilled (.object (2*i+2)))) := by
  induction requests with
  | nil => rfl
  | cons i requests ih =>
    change AsyncEdge.Op.settle i (ended.result i) :: commands _ = _
    rw [ih]
    rfl

theorem closed {s f i r t ops} (step : Finish s f i ⟨.answer .completed r,none⟩ t ops) :
    ∃ rest more, s.queue.pending = i :: rest ∧
      Drain (nexts rest) more [] ∧ t.queue.pending = [] ∧
      t.queue.delivered = s.queue.delivered ++ [(i,r)] ++ more ∧
      ops = commands ((i,r) :: more) := by
  cases step with
  | @close _ rest hd =>
    refine ⟨rest,_,hd,flush_next rest,rfl,rfl,?_⟩
    change _ = .settle i (r.result i) :: commands _
    rw [close_commands]

theorem executable_close {s f i r t ops}
    (step : AsyncReentry.finish s f i ⟨.answer .completed r,none⟩ = some (t,ops)) :
    ∃ rest more, s.queue.pending = i :: rest ∧
      Drain (nexts rest) more [] ∧ t.queue.pending = [] ∧
      t.queue.delivered = s.queue.delivered ++ [(i,r)] ++ more ∧
      ops = commands ((i,r) :: more) :=
  closed (AsyncReentry.finish_iff.mp step)

end JsProof.Test262.AsyncGeneratorDrain
