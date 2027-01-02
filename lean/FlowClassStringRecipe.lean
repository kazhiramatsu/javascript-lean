import FlowClassStringPlan
import ObjectStringBuildPlan

/-! Reuse the string conversion dispatcher. A RangeError is an abrupt
    completion. Exceeding a model capacity has no successful trace. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.TextRecipe
open Objects
open Linear (effect sequence machine effect_of_implements)
open StringPlan (Methods Models request request_iff)
open Objects.Strings.Build (Recipe Finish Report Execution)
variable {S A : Type} {m : Methods S} {ops : Strings.Ops S}

abbrev Program (S : Type) := Linear.Code (Heap S) (Report S)

def finish (c : Finish) (events : List Strings.Event) : Program S :=
  .read fun h => .done ⟨c,h,events⟩

def resume (r : Strings.Request A) (k : A → Program S) : Objects.Completion A → Program S
  | .typeError => finish .typeError [r.record .typeError]
  | .throwValue e => finish (.throwValue e) [r.record (.throwValue e)]
  | .normal a => (k a).bind fun t => .done (t.prepend (r.record (.normal a)))

def compile (m : Methods S) (ops : Strings.Ops S) : Recipe → Program S
  | .done v => finish (.value v) []
  | .typeError => finish .typeError []
  | .rangeError => finish .rangeError []
  | .unavailable => .blocked "outside the construction budget"
  | .ask r k => (request m ops r).bind (resume r (fun a => compile m ops (k a)))

def pair (out : Report S) := (out,out.heap)

theorem compile_effect (ok : Models m ops) (p h) :
    effect (compile m ops p) h = (p.run ops h).map pair := by
  induction p generalizing h with
  | done | typeError | rangeError | unavailable => rfl
  | ask r k ih =>
    rw [compile,sequence,effect_of_implements (request_iff ok r),Recipe.run]
    cases r.invoke ops h with
    | none => rfl
    | some result =>
      rcases result with ⟨(a|_|_),t⟩ <;> try rfl
      dsimp only [Option.bind_eq_bind,Option.bind_some,resume]
      rw [sequence,ih]
      cases (k a).run ops t <;> rfl

end JsProof.Flow.TextRecipe
