import FlowClassStringExoticBox

/-! Compute the power, rounded subtraction and conversion in
    order. The concrete engine only needs agreement at this occurrence's
    operands. Literal keys require no floating-point assumption. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringExotic.ExoticFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms fetch insist)
open Flow.OrdinaryAccess (get set)
open Flow.NoAccessors (forbid)
open BoxedBrand (Receiver Family State World initial freshId boxing)
open Values (Text Datum Number)
open PrimitiveHome (key)

open Objects.Compound.Power (Engine)
open Flow.Linear.Query (Reads)

def power (engine : Option Engine) (x n : Nat) :=
  match engine with
  | none => Number.ofNat (x^n)
  | some f => f (.ofNat x) (.ofNat n)

def operand (engine : Option Engine) : Subscript → Code Datum
  | .literal d => .done d
  | .powerMinus x n d =>
    (Flow.Plan.done (power engine x n)).bind fun pow =>
      fetch (JsProof.Test262.Compound.ArithmeticNumber.sum pow (Number.ofNat d).negate) fun v =>
        .done (.number v)

theorem operand_reads (q h) : Reads h (operand none q) q.target := by
  cases q with
  | literal => rfl
  | powerMinus x n d =>
    rw [Reads,operand,Subscript.target,sequence,effect,power]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    cases JsProof.Test262.Compound.ArithmeticNumber.sum (Number.ofNat (x^n)) (Number.ofNat d).negate <;> rfl

theorem agrees {q : Subscript} {f : Engine} (ok : q.assumes f) :
    operand (some f) q = operand none q := by
  cases q with
  | literal => rfl
  | powerMinus x n d =>
    change f (.ofNat x) (.ofNat n) = Number.ofNat (x^n) at ok
    rw [operand,operand,power,power,ok]

def convertPlan (d : Datum) : Code Text :=
  fetch (StringScripts.codec.asText (.primitive d)) fun
  | .normal s => insist (available s) (.done s)
  | _ => .blocked "key conversion failed"

theorem convert_reads (d h) : Reads h (convertPlan d) (convert d) := by
  rw [Reads,convertPlan,convert]
  cases StringScripts.codec.asText (.primitive d) with
  | none => rfl
  | some r =>
    cases r with
    | normal s =>
      dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
      cases available s <;> rfl
    | _ => rfl

def subscript (engine : Option Engine) (q : Subscript) : Code Text :=
  (operand engine q).bind convertPlan

theorem subscript_iff {q h name t} :
    Runs machine (subscript none q) h name t ↔ Resolves q name ∧ t = h := by
  have reads : Reads h (subscript none q) q.key :=
    (operand_reads ..).bind (fun _ => convert_reads ..)
  rw [← Flow.VM.execution_iff,reads.trace]
  refine ⟨fun ⟨got,eq⟩ => ⟨resolves got,eq⟩,?_⟩
  rintro ⟨⟨safe,d,first,second,_⟩,eq⟩
  refine ⟨?_,eq⟩
  rw [Subscript.key,first,Option.bind_some,convert,second]
  exact ite_eq_left safe

end JsProof.Test262.StringExotic.ExoticFlow
