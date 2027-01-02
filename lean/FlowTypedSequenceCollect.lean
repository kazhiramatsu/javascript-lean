import FlowLinearOptional
import ObjectIteratorIndexedDrain

/-! Drain indexed iterators with distinct next, done and value steps.
The final done result consumes exactly one additional step. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Flow.TypedSequence
open Linear (Code expansion effect fetch sequence lookup_eq continue_eq)
open Objects.Iteration.Indexed (World Ops read collect collect_iff Collected)
open Objects.IteratorResult (doneKey valueKey)
variable {S : Type} {op : Ops S} {s t : World S} {xs : List Objects.Value} {n : Nat}

def drain (op : Ops S) : Nat → Code (World S) (List Objects.Value)
  | 0 => .blocked "no next step available"
  | n+1 =>
    (Plan.action (Objects.Iteration.Indexed.next op) "indexed next failed").bind fun id =>
      .read fun t => fetch (read t.heap id doneKey) fun
        | .primitive (.flag true) => .done []
        | .primitive (.flag false) =>
          fetch (read t.heap id valueKey) fun item =>
            (drain op n).bind fun rest => .done (item::rest)
        | _ => .blocked "expected boolean done"

theorem drain_effect (op : Ops S) (n : Nat) (s : World S) :
    effect (drain op n) s = collect op n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [drain,sequence,Linear.action,collect]
    apply continue_eq
    rintro ⟨id,t⟩
    rw [effect]
    apply lookup_eq
    intro v
    cases v with
    | primitive d =>
      cases d with
      | flag done =>
        cases done with
        | true => rfl
        | false =>
          dsimp only
          apply lookup_eq
          intro item
          rw [sequence,ih]
          cases collect op n t <;> rfl
      | _ => rfl
    | _ => rfl

theorem drain_iff :
    VM.Trace expansion (VM.start (drain op n) s) (VM.start (.done xs) t) ↔
      Collected op s xs t ∧ xs.length < n := by
  rw [Linear.trace_iff,drain_effect,collect_iff]

end JsProof.Flow.TypedSequence
