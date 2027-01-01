import FlowClassCommandGuard

/-! Sequencing for an expression that returns both a result and an
    updated world. In particular the statement does not reuse the
    world where the expression started. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Linear.Gate
open Commands (receipt)
variable {W A : Type} {s : W} {x : Code W A} {f : Option (A × W)}
    {next : A → Code W Unit}

theorem value {g : A × W → Option W}
    (head : effect x s = f)
    (later : ∀ v t, effect (next v) t = (g (v,t)).map receipt) :
    effect (x.bind next) s =
      (f >>= g).map receipt := by
  rw [sequence,head]
  cases f with
  | none => rfl
  | some p => cases p; exact later _ _

end JsProof.Flow.Linear.Gate
