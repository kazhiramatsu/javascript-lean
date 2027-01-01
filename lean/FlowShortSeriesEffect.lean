import FlowShortSeries

/-! Evaluate a short-circuiting sequence ending in a default result.
The first instruction can return a value, fall through, or block. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Flow.ShortSeries
open Linear (Code effect)

variable {S C A : Type} {op : C → Code S (Option A)}

theorem finish_cons (c : C) (cs : List C) (fallback : A) (s : S) :
    effect (finish op fallback (c :: cs)) s =
      (effect (op c) s >>= fun pair =>
        match pair.1 with
        | none => effect (finish op fallback cs) pair.2
        | some a => some (a,pair.2)) := by
  rw [finish,Linear.sequence,compile,Linear.sequence]
  rcases effect (op c) s with _|⟨(_|_),u⟩
  · rfl
  · exact (Linear.sequence (compile op cs) (fun result => .done (result.getD fallback)) u).symm
  · rfl

end JsProof.Flow.ShortSeries
