import Test262OperatorHooksRun

/-!
The object may be on either side of the shift. Exact calls and preserved effects hold for every previous trace, including all abrupt completions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OperatorHooks
open JsProof.Values (Text Number Datum)
open JsProof.Objects
open GeneratorMeta (V key fn hidden num str)
open Assignments (ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take start finish textToken numberToken booleanToken)

def shifted (us first : Bool) (n : Number) (v : V) (h : Store) : Option Answer :=
  (if first then Compound.compute (op us) v (number n)
   else Compound.compute (op us) (number n) v).map (fun r => (r,h))

theorem shift_iff {o named us first n prev out} :
    evaluate o (.shift named us first n) prev = some out ↔
    (project o (heap o named prev)).bind (shifted us first n) = some out := by
  have eq : evaluate o (.shift named us first n) prev =
      (project o (heap o named prev)).bind (shifted us first n) := by
    rw [shift_read]
    cases us <;> cases first <;> cases o with
    | direct p other => cases p <;> cases other <;> rfl
    | both y | fallback y =>
      cases y with
      | atom p => cases p <;> rfl
      | fresh => rfl
  rw [eq]

def Mode.trace (o : Literal) : Mode → Trace
  | .logical => []
  | .unary _ | .shift .. => o.trace

theorem kept {o mode prev out} (run : evaluate o mode prev = some out) :
    out.2.extra = prev ++ mode.trace o := by
  cases mode with
  | logical =>
    rw [logical] at run
    cases run
    exact (List.append_nil _).symm
  | unary u =>
    have keep := events o true prev
    rw [unary_iff] at run
    cases hit : project o (heap o true prev) with
    | mk c h =>
      rw [hit] at run keep
      cases c with
      | throwValue | typeError => cases run; exact keep
      | normal v =>
        change u.operation v h = some out at run
        cases v with
        | primitive p => cases p <;> cases run; exact keep
        | symbol | object => cases run
  | shift named us first n =>
    have keep := events o named prev
    rw [shift_iff] at run
    cases hit : project o (heap o named prev) with
    | mk c h =>
      rw [hit] at run keep
      cases c with
      | throwValue | typeError => cases run; exact keep
      | normal v =>
        change shifted us first n v h = some out at run
        unfold shifted at run
        generalize (if first then Compound.compute (op us) v (number n)
          else Compound.compute (op us) (number n) v) = a at run
        cases a <;> cases run
        exact keep

theorem abrupt {o m prev c h} (numeric : m ≠ Mode.logical)
    (seen : project o (heap o m.bound prev) = (c,h))
    (error : c = .typeError ∨ ∃ v, c = .throwValue v) :
    evaluate o m prev = some (c,h) := by
  cases m with
  | logical => exact False.elim (numeric rfl)
  | unary u =>
    rw [unary_iff]
    change project o (heap o true prev) = _ at seen
    rw [seen]
    rcases error with rfl | ⟨_,rfl⟩ <;> rfl
  | shift named us first n =>
    rw [shift_iff]
    change project o (heap o named prev) = _ at seen
    rw [seen]
    rcases error with rfl | ⟨_,rfl⟩ <;> rfl

end JsProof.Test262.OperatorHooks
