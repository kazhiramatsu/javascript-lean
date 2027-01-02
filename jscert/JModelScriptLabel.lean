import FlowJumpRoute
import Test262LabelAwait
import Test262LabelYield

/-!
These are Script LabelIdentifiers, not generator or async operations.
The VM emits an ordinary value and the enclosing label handles the result.
Incoming statement values cannot overwrite this nonempty completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ScriptLabel
open Test262 Test262.LabelValue
open AnnexEvalComposition (Trace)
open GeneratorMeta (V num)
variable {p : LabelValue.Program} {family : Family} {S : Type}
    {labels : List String} {s t : S} {r : TryFlow.Result V}

def mark (p : LabelValue.Program) : JumpRoute.Item S V :=
  JumpRoute.label p.name (fun _ => .done (.normal (some (num p.value))))

theorem trace_iff : Trace (mark p labels) s r t ↔ act p labels s = some (r,t) := by
  have same : TryFlowComposition.Implements (S := S) (mark p labels) (act p labels) :=
    JumpRoute.label_eq (item := fun _ => .done (.normal (some (num p.value))))
      (orig := fun _ => TryFlow.value (num p.value)) (fun _ _ => rfl) p.name labels
  rw [Trace,Flow.Linear.trace_iff,same s]

theorem result : Trace (mark p labels) s r t ↔
    r = .normal (some (num p.value)) ∧ s = t := by
  rw [trace_iff,evaluated]
  exact ⟨fun h => by cases h; exact ⟨rfl,rfl⟩,fun ⟨h,k⟩ => by cases h; cases k; rfl⟩

theorem kept (done : Trace (mark p labels) s r t) (earlier : V) :
    TryFlow.restore earlier (r,t) = (.normal (some (num p.value)),s) := by
  obtain ⟨rfl,rfl⟩ := result.mp done
  rfl

def Evidence (f : Family) (p : LabelValue.Program) :=
  p.name = f.name ∧ p.value ≤ 2^53 ∧
  ∀ {S : Type} (ls : List String) (u : S),
    Trace (mark p ls) u (.normal (some (num p.value))) u

theorem allowed (name : p.name = family.name) (strict : Bool)
    (ok : supports family strict) : Allowed {strict} p := by
  obtain ⟨n,e,v⟩ := p
  change n = _ at name
  subst n
  cases family with
  | awaiting => exact script_await strict e v
  | yielding => exact (script_yield strict e v).mpr ok

theorem observed_iff : Evidence family p ↔ Observed family p := by
  constructor
  · rintro ⟨name,bound,run⟩
    exact ⟨name,bound,allowed name,Values.Number.natural_exact bound,
      fun ls u => trace_iff.mp (run ls u)⟩
  · rintro ⟨name,bound,_,_,run⟩
    exact ⟨name,bound,fun ls u => trace_iff.mpr (run ls u)⟩

theorem ruled_out (ok : Evidence family p) (c : Context) (forbidden :
    c.isModule = true ∨
    (family = .awaiting ∧ c.awaitParam = true) ∨
    (family = .yielding ∧ c.yieldParam = true)) :
    ¬Allowed c p := by
  rcases forbidden with mod | ⟨rfl,h⟩ | ⟨rfl,h⟩
  · exact no_module mod (by cases family <;> first | exact Or.inl ok.1 | exact Or.inr ok.1)
  · exact no_parameter (.inl ⟨ok.1,h⟩)
  · exact no_parameter (.inr ⟨ok.1,h⟩)

end JsProof.JSCert.Registered.ScriptLabel
