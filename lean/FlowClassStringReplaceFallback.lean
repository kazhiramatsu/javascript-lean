import FlowClassStringReplaceCalls

/-! After the symbol protocol falls back, convert the receiver then
    the search operand. Test callability on the resulting heap. A
    thrown conversion has no attempted callback index. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.CallReplacement
open Objects
open Objects.Strings.Replacement (Mode)
open Values (Text)
open Linear (effect sequence machine effect_of_implements)
open ObjectEffect (next chain)
open TextReplacement (findAll indices)
variable {S : Type} {m : Coercion.Methods S Empty Empty} {ops : Strings.Ops S}

def convert (m : Coercion.Methods S Empty Empty) (ops : Strings.Ops S)
    (v : Objects.Value) (k : Text → Program S) : Program S :=
  (PatternActions.text m ops v).bind fun
  | .normal s => k s
  | .throwValue e => finish (.throwValue e) []
  | .typeError => finish .typeError []

theorem conversion (ok : Coercion.Models machine m ops.conversion)
    {k : Text → Program S} {next : Text → Heap S → Option (Strings.Functional.Trace S)}
    (later : ∀ s h, effect (k s) h = (next s h).map pair) (v h) :
    effect (convert m ops v k) h = (Strings.Replacement.convert ops h v next).map pair := by
  rw [convert,sequence,effect_of_implements (PatternActions.text_iff (ops := ops) ok v),
    Strings.Replacement.convert]
  cases Strings.toText ops h v with
  | none => rfl
  | some p =>
    rcases p with ⟨(v|_|_),t⟩ <;> try rfl
    exact later v t

def template (mode : Mode) (s q d : Text) : Program S :=
  (TextReplacement.replace mode s q d).bind fun out =>
    if Strings.allowed out then finish (.normal out) [] else .blocked "oversized replacement"

theorem template_effect (mode s q d) (h : Heap S) :
    effect (template mode s q d) h = (Strings.Replacement.template mode s q d h).map pair := by
  rw [template,sequence,TextReplacement.replace_effect,Strings.Replacement.template]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  cases Strings.allowed (Strings.Replacement.applyText mode s q d) <;> rfl

def select (m : Coercion.Methods S Empty Empty) (ops : Strings.Ops S)
    (mode : Mode) (replacement : Objects.Value) (s q : Text) : Program S :=
  .read fun h =>
    if m.callable h replacement then calls m ops mode ⟨replacement,s,q⟩
    else convert m ops replacement (template mode s q)

theorem selection (ok : Coercion.Models machine m ops.conversion) (mode v s q h) :
    effect (select m ops mode v s q) h =
      (Strings.Replacement.select ops mode v s q h).map pair := by
  rw [select,effect,ok.callable,Strings.Replacement.select]
  cases ops.conversion.callable h v with
  | false => exact conversion ok (template_effect mode s q) v h
  | true => exact calls_effect ok ..

def fallback (m : Coercion.Methods S Empty Empty) (ops : Strings.Ops S)
    (r : Strings.Replacement.Request) : Program S :=
  convert m ops r.receiver fun s =>
    convert m ops r.pattern (select m ops r.mode r.replacement s)

theorem fallback_effect (ok : Coercion.Models machine m ops.conversion) (r h) :
    effect (fallback m ops r) h = (Strings.Replacement.fallback ops r h).map pair := by
  rw [fallback,Strings.Replacement.fallback]
  apply conversion ok
  intro s t
  exact conversion ok (selection ok r.mode r.replacement s) r.pattern t

theorem fallback_iff (ok : Coercion.Models machine m ops.conversion) {r h out t} :
    Runs machine (fallback m ops r) h out t ↔
      Strings.Replacement.Fallback ops r h out ∧ out.heap = t := by
  rw [exact_run (fallback_effect ok ..),Strings.Replacement.fallback_iff]

end JsProof.Flow.CallReplacement
