import FlowClassStringCodesShared

/-! Allocate all inputs before the first ToNumber. Each successful conversion appends its own UTF-16 fragment. A conversion failure or range error bypasses every later conversion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCodes.CodesFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State proto getter)
open StringScripts.StringFlow (Code V get get_effect harness)
open StringCalls.ArgumentFlow (input input_effect args_effect)
open PrimitiveHome (key)
open Values (Text)

open Flow.Linear (effect_of_implements)
open Flow.Linear.Gate (receiving)
open Flow.PatternActions (number number_iff)
variable {S : Type} {ops : Strings.Ops S} {casts : Flow.Coercion.Methods S Empty Empty}

def convert (casts : Flow.Coercion.Methods S Empty Empty) (ops : Strings.Ops S)
    (m : Method) (acc : Text) : List V → Flow.Linear.Code (Heap S) Result
  | [] => insist (Strings.allowed acc) (.done (.text acc))
  | v :: vs => (number casts ops v).bind fun
    | .typeError => .done .typeError
    | .throwValue e => .done (.thrown e)
    | .normal n => match fragment m n with
      | none => .done .rangeError
      | some b => convert casts ops m (acc ++ b) vs

theorem convert_effect (ok : Flow.Coercion.Models machine casts ops.conversion)
    (m acc xs h) :
    effect (convert casts ops m acc xs) h = walk ops m h acc xs := by
  induction xs generalizing h acc with
  | nil => rw [convert,walk];cases Strings.allowed acc <;> rfl
  | cons v xs ih =>
    rw [convert,walk]
    apply receiving (effect_of_implements (number_iff (ops := ops) ok v) h)
    intro result t
    cases result with
    | normal n =>
      dsimp only
      cases fragment m n with
      | none => rfl
      | some b => exact ih (acc ++ b) t
    | _ => rfl

theorem walk_runs (ok : Flow.Coercion.Models machine casts ops.conversion)
    {m acc xs h out t} :
    Runs machine (convert casts ops m acc xs) h out t ↔ Walk ops m h acc xs (out,t) := by
  rw [Flow.Linear.runs_iff,convert_effect (ops := ops) ok,walk_iff]

theorem interrupted {casts : Flow.Coercion.Methods S Empty Empty}
    {ops : Strings.Ops S} (ok : Flow.Coercion.Models machine casts ops.conversion)
    {m acc xs h out t} (ran : Runs machine (convert casts ops m acc xs) h out t)
    (error : ∀ s, out ≠ .text s) (more : List V) :
    Runs machine (convert casts ops m acc (xs ++ more)) h out t :=
  (walk_runs (ops := ops) ok).mpr (((walk_runs (ops := ops) ok).mp ran).abrupt error)

def applyMethod (c : Call) : Code Result :=
  (Flow.Events.compile input c.inputs).bind fun vs =>
    convert StringCalls.ArgumentFlow.methods StringCalls.ops c.method [] vs

theorem apply_iff {c h out t} :
    Runs machine (applyMethod c) h out t ↔ Dispatched h c (out,t) := by
  rw [applyMethod,Runs.bind_iff]
  exact ⟨fun ⟨vs,s,ready,called⟩ => ⟨vs,s,inputs_iff.mp ready,(walk_runs (ops := StringCalls.ops) StringCalls.ArgumentFlow.models).mp called⟩,
    fun ⟨vs,s,ready,called⟩ => ⟨vs,s,inputs_iff.mpr ready,(walk_runs (ops := StringCalls.ops) StringCalls.ArgumentFlow.models).mpr called⟩⟩

end JsProof.Test262.StringCodes.CodesFlow
