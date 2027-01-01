import FlowClassStringConvert
import FlowClassLinearScope
import FlowClassLinearFallback
import ObjectStringPlan

/-! Compile the typed request tree of a string method into ordinary
    Flow instructions. The result contains the exact conversion events
    and the final heap. Each continuation runs on its predecessor's heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.StringPlan
open Objects
open Values (Datum Text Number)
open Linear (effect sequence machine emit effect_of_implements)
open ObjectEffect (Code next chain)
open Effect (Implements)
variable {S A : Type}

structure Methods (S : Type) where
  conversion : Coercion.Methods S Empty Empty
  regexp : Objects.Value → Code S Empty Empty Bool

structure Models (m : Methods S) (ops : Strings.Ops S) : Prop where
  convert : Coercion.Models machine m.conversion ops.conversion
  probe : ∀ v, Implements machine (m.regexp v) (fun h => ops.isRegExp h v)

variable {m : Methods S} {ops : Strings.Ops S}

def request (m : Methods S) (ops : Strings.Ops S) :
    Strings.Request A → Code S Empty Empty A
  | .text v => PatternActions.text m.conversion ops v
  | .number v => PatternActions.number m.conversion ops v
  | .regexp v => m.regexp v

theorem request_iff (ok : Models m ops) (r : Strings.Request A) :
    Implements machine (request m ops r) (fun h => r.invoke ops h) := by
  cases r with
  | text v => exact PatternActions.text_iff (ops := ops) ok.convert v
  | number v => exact PatternActions.number_iff (ops := ops) ok.convert v
  | regexp v => exact ok.probe v

abbrev Program (S : Type) := Linear.Code (Heap S) (Strings.Trace S)

def finish (c : Objects.Completion Datum) (events : List Strings.Event) : Program S :=
  .read fun h => .done ⟨c,h,events⟩

def resume (r : Strings.Request A) (k : A → Program S) : Objects.Completion A → Program S
  | .typeError => finish .typeError [r.record .typeError]
  | .throwValue e => finish (.throwValue e) [r.record (.throwValue e)]
  | .normal a => (k a).bind fun t => .done (t.prepend (r.record (.normal a)))

def compile (m : Methods S) (ops : Strings.Ops S) : Strings.Plan → Program S
  | .done v => finish (.normal v) []
  | .typeError => finish .typeError []
  | .ask r k => (request m ops r).bind (resume r (fun a => compile m ops (k a)))

def pair (out : Strings.Trace S) := (out,out.heap)

theorem compile_effect (ok : Models m ops) (p h) :
    effect (compile m ops p) h = (p.run ops h).map pair := by
  induction p generalizing h with
  | done | typeError => rfl
  | ask r k ih =>
    rw [compile,sequence,effect_of_implements (request_iff ok r),Strings.Plan.run]
    cases r.invoke ops h with
    | none => rfl
    | some result =>
      rcases result with ⟨(a|_|_),t⟩ <;> try rfl
      dsimp only [Option.bind_eq_bind,Option.bind_some,resume]
      rw [sequence,ih]
      cases (k a).run ops t <;> rfl

end JsProof.Flow.StringPlan
