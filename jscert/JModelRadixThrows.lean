import JModelRadixPoison
import FlowSeries

/-!
Every assertion operates on the heap produced by its predecessor.
The receiver is local to the call. The argument, exception objects
and observations persist, even across abrupt completions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 16000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.RadixFailure
open Test262 Test262.NumberRadix.Poison
open DataViewPrimitive (ResultHeap)
open AsyncMachine (Ends)
variable {call : RadixCall.Observer} {k : Tail}
  {h t : ResultHeap} {p : NumberRadix.Poison.Program}

def block (call : RadixCall.Observer) (k : Tail) :=
  Flow.Series.compile (statement call k)

theorem block_iff (ready : Ready h) :
    Ends (block call k p) h () t ↔ Run h p t := by
  induction p generalizing h with
  | nil =>
    rw [AsyncMachine.relation,block,Flow.Series.empty]
    exact ⟨fun eq => eq ▸ Run.nil,fun run => by cases run; rfl⟩
  | cons q qs ih =>
    rw [AsyncMachine.relation,block,Flow.Series.cons]
    constructor
    · rintro ⟨u,one,more⟩
      obtain ⟨ok,rfl⟩ := (statement_iff ready).mp (AsyncMachine.relation.mpr one)
      exact .step ok ((ih ready.again).mp (AsyncMachine.relation.mpr more))
    · intro run
      cases run with
      | step checked tail =>
        exact ⟨_,AsyncMachine.relation.mp ((statement_iff ready).mpr ⟨checked,rfl⟩),
          AsyncMachine.relation.mp ((ih ready.again).mpr tail)⟩

def Executed (p : NumberRadix.Poison.Program) : Prop :=
  let u := last NumberRadix.Poison.start p
  p.isEmpty = false ∧
  (∀ call k, Ends (block call k p) NumberRadix.Poison.start () u) ∧
  u.nodes.length = NumberRadix.Poison.start.nodes.length + p.length ∧
  u.extra.length = NumberRadix.Poison.start.extra.length + 3 * p.length ∧
  ∀ i obj, NumberRadix.Poison.start.node i = some obj → u.node i = some obj

theorem executed : Verified p ↔ Executed p := by
  constructor
  · rintro ⟨hasCalls,run⟩
    exact ⟨hasCalls,fun _ _ => (block_iff initial).mpr run,run.count.1,run.count.2,
      fun _ _ => run.frame⟩
  · intro ok
    exact ⟨ok.1,(block_iff initial).mp
      (ok.2.1 (fun _ _ _ s => (.typeError,s)) (fun _ _ => .blocked "unreachable"))⟩

end JsProof.JSCert.Registered.RadixFailure
