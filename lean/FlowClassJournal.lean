import FlowClassBatches
import FlowLinear

/-! Compile commands which can emit zero, one or several observations.
    A prefix need not emit an event to affect the following command. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Linear.Journal

variable {W E C : Type} {op : C → Code W (List E)}
    {step : W → C → Option (List E × W)}
    {walk : W → List C → Option (List E × W)}

def more (xs : List E) (r : List E × W) := (xs ++ r.1,r.2)

theorem exact_run (one : ∀ c s, effect (op c) s = step s c)
    (nil : ∀ s, walk s [] = some ([],s))
    (head : ∀ s c cs, walk s (c::cs) = (step s c >>= fun r =>
      (walk r.2 cs).map (more r.1))) (cs : List C) (s : W) :
    effect (Batches.compile op cs) s = walk s cs := by
  induction cs generalizing s with
  | nil => exact (nil s).symm
  | cons c cs ih =>
    rw [Batches.compile,sequence,one,head]
    cases step s c with
    | none => rfl
    | some r =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,ih]
      cases walk r.2 cs <;> rfl

theorem append {cs ds es s t} :
    VM.Trace expansion (VM.start (Batches.compile op (cs ++ ds)) s)
      (VM.start (.done es) t) ↔
      ∃ xs u ys,
        VM.Trace expansion (VM.start (Batches.compile op cs) s)
          (VM.start (.done xs) u) ∧
        VM.Trace expansion (VM.start (Batches.compile op ds) u)
          (VM.start (.done ys) t) ∧ es = xs ++ ys :=
  Batches.trace_append

end JsProof.Flow.Linear.Journal
