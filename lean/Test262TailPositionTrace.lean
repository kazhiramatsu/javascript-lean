import Test262TailPositionExec

/-!
For every initial exact nonnegative integer through 2^53 the transfer count is exactly the initial input, only the bottom activation increments the observable counter, and one more body evaluation is necessary and sufficient. The stack bound measures ECMAScript contexts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TailPosition
open GeneratorMeta (V key num ascii)
open Objects (Object)
open TemplateTail (Stack Label Within limit)
open CallTail (Context Transfer)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take start finish)

open TemplateTail (initializeHelper helpers)
open CallTail (begin entry resume finalState)

def execute (p : Program) (n : Nat) (ks : Stack) (fuel : Nat) := do
  let g ← initializeHelper n
  let c ← entry .self ks g
  resume .self (← run p fuel c)

structure Execution (p : Program) (n : Nat) (ks : Stack) : Prop where
  route : ∃ r, Reached true p r
  helper : initializeHelper n = some (helpers n)
  entry : CallTail.entry .self ks (helpers n) = some (begin .self ks n)
  trace : Trace p ks (begin .self ks n) n (finalState .self ks)
  bounded : CallTail.Bounded .self ks (begin .self ks n) n
  result : (finalState .self ks).result = .undef
  script : resume .self (finalState .self ks) = some (.undef,ks)

theorem arbitrary (valid : Reached true p route) (ks : Stack) (safe : n ≤ limit) :
    Execution p n ks :=
  let proof := CallTail.arbitrary .self ks safe
  ⟨⟨_,valid⟩,proof.helper,proof.entry,(trace_iff valid).mpr proof.trace,proof.bounded,
    proof.result,proof.script⟩

theorem Execution.budget (actual : Execution p n ks) (fuel : Nat) :
    execute p n ks fuel = if n < fuel then some (.undef,ks) else none := by
  obtain ⟨_,valid⟩ := actual.route
  have same := (trace_iff valid).mp actual.trace
  unfold execute
  rw [actual.helper]
  change (CallTail.entry .self ks (helpers n) >>= fun c => run p fuel c >>= resume .self) = _
  rw [actual.entry]
  change (run p fuel (begin .self ks n) >>= resume .self) = _
  rw [run_eq valid,same.exact]
  split
  · exact actual.script
  · rfl

theorem Execution.unique (actual : Execution p n ks)
    (other : Trace p ks (begin .self ks n) m z) : n = m ∧ finalState .self ks = z := by
  obtain ⟨_,valid⟩ := actual.route
  exact ((trace_iff valid).mp actual.trace).unique ((trace_iff valid).mp other)

theorem stable_count (valid : Reached true p route) (ks : Stack) (safe : n+1 ≤ limit) :
    let c := CallTail.current .self ks .undef (n+1)
    let d := CallTail.current .self ks .undef n
    step p c = some (.again d) ∧
    WithEval.fetch (CallTail.ctx "callCount") d.scope WithEval.globalScope d.world =
      some (num 0,d.world) :=
  ⟨(activated valid ks safe).1,(CallTail.proper .self ks .undef safe).preserved.2.2.2.2.2⟩

theorem once (valid : Reached true p route) (ks : Stack) :
    step p (CallTail.current .self ks .undef 0) = some (.done (finalState .self ks)) ∧
    WithEval.fetch (CallTail.ctx "callCount") [WithEval.globalScope]
      WithEval.globalScope (finalState .self ks).world =
        some (num 1,(finalState .self ks).world) :=
  ⟨(step_eq valid _).trans (CallTail.done .self ks .undef),rfl⟩

end JsProof.Test262.TailPosition
