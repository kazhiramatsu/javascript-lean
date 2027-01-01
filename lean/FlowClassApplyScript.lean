import FlowClassApplyProperty
import FlowClassRetarget
import FlowClassSeries
import FlowClassLinearGuard
import FlowDescriptorsFile

/-! Reuse the expression and statement plans without introducing any
    requests. Normal-result consumers reject abrupt outcomes explicitly. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.Descriptors.ApplyFlow
open Objects DescriptorScripts
open Objects.Properties (Fields Method)
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit effect_of_implements)
open Flow.Linear.Query (Reads)
open Flow.ObjectEffect (next)

open Flow.Linear.Commands (receipt)

def block (strict helper : Bool) (ss : List Statement) : Step Unit :=
  Flow.RequestFree.embed (Descriptors.compile strict helper ss)

theorem block_iff {strict helper ss h t} :
    Runs machine (block strict helper ss) h () t ↔ Sequence strict helper h ss t :=
  Flow.RequestFree.runs_iff.trans (Descriptors.sequence_iff (sys := Descriptors.isolated))

theorem block_effect (strict helper ss h) :
    effect (block strict helper ss) h = (run strict helper h ss).map receipt := by
  apply Flow.Linear.to_effect
  intro t
  exact block_iff.trans DescriptorScripts.run_iff.symm

def value (e : DescriptorScripts.Expr) : Step V :=
  (Flow.RequestFree.embed (Descriptors.expr e)).bind fun
  | .normal x => .done x
  | _ => .blocked "expression must complete normally"

theorem value_effect (e h) : effect (value e) h = checkValue h e := by
  have evalStep : effect (Flow.RequestFree.embed (Descriptors.expr e)) h = eval h e := by
    apply Flow.Linear.effect_of_implements (f := fun t => eval t e)
    intro s v t
    exact Flow.RequestFree.runs_iff.trans (Descriptors.expr_iff (sys := Descriptors.isolated))
  rw [value,sequence,evalStep,checkValue]
  cases eval h e with
  | none => rfl
  | some result => rcases result with ⟨_|_|_,_⟩ <;> rfl

def performDefinition (reflect : Bool) (obj key : V) (attrs : DescriptorScripts.Expr) : Step Unit :=
  (value attrs).bind fun d =>
  (define reflect obj key d).bind fun
  | .normal _ => .done ()
  | _ => .blocked "abrupt property definition"

theorem definition_effect (reflect obj key attrs h) :
    effect (performDefinition reflect obj key attrs) h =
      (do
        let (fields,t) ← checkValue h attrs
        let (.normal _,u) ← defineSingle t reflect obj key fields | none
        return u).map receipt := by
  rw [performDefinition,sequence,value_effect]
  cases checkValue h attrs with
  | none => rfl
  | some r =>
    rcases r with ⟨fields,t⟩
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,define_effect]
    cases defineSingle t reflect obj key fields with
    | none => rfl
    | some result => rcases result with ⟨_|_|_,_⟩ <;> rfl

end JsProof.Test262.Descriptors.ApplyFlow
