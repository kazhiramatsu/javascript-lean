import Test262ForInEvalAction

/-!
Across any terminating traversal in this fragment, an empty
loop retains its initial accumulator and completion. A nonempty loop
returns exactly its last assignment. The observed key is the final
element of the delivered list.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInEval
open JsProof.Values (Text)
open JsProof.Objects (Heap)
open GeneratorMeta (ascii key str)
open ForOf.Lexical (Atom num)
open ForInReturn (Trace Body Outcome)

def Result (initial : Heap State) (prior : ForOf.Scalar) (out : Outcome State) : Prop :=
  out.heap.nodes = initial.nodes ∧
   ((out.keys = [] ∧ out.heap.extra = initial.extra ∧ out.exit = .normal (some prior)) ∨
    (∃ previous k, out.keys = previous ++ [k] ∧ out.heap.extra.index = some k ∧
      out.exit = .normal (some (.text out.heap.extra.output))))

theorem carry {id named labels n prior h c out}
    (w : Trace (visit id named) labels n prior h c out) : Result h prior out := by
  induction w with
  | done => exact ⟨rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩
  | skip _ _ ih => exact ih
  | stop _ body never =>
    obtain ⟨_,_,_,_,_,rfl⟩ := visited body
    cases never
  | @more h c k next e t n prior out _ body _ _ ih =>
    obtain ⟨v,s,_,_,rfl,rfl⟩ := visited body
    obtain ⟨same,done|last⟩ := ih
    · obtain ⟨keys,stable,exit⟩ := done
      refine ⟨same,Or.inr ⟨[],k,?_,?_,?_⟩⟩
      · exact congrArg (List.cons k) keys
      · exact congrArg State.index stable
      · change out.exit = .normal (some (.text out.heap.extra.output))
        rw [stable]
        exact exit
    · obtain ⟨earlier,lastKey,keys,index,exit⟩ := last
      exact ⟨same,Or.inr ⟨k::earlier,lastKey,congrArg (List.cons k) keys,index,exit⟩⟩

theorem nonempty {id named labels n prior h c out}
    (w : Trace (visit id named) labels n prior h c out) (visited : out.keys ≠ []) :
    out.heap.nodes = h.nodes ∧ out.keys.Nodup ∧
    out.exit = .normal (some (.text out.heap.extra.output)) ∧
      ∃ earlier k, out.keys = earlier ++ [k] ∧ out.heap.extra.index = some k := by
  obtain ⟨same,early|⟨earlier,k,keys,index,exit⟩⟩ := carry w
  · exact False.elim (visited early.1)
  · exact ⟨same,w.once,exit,earlier,k,keys,index⟩

end JsProof.Test262.ForInEval
