import FlowAssignExprAccessTrial

/-!
The first counted update changes the state used by the ordinary middle
write and by the second counted update. Both the expression result and
the subsequent property read are verified. The conversion trial checks
the actual number of calls to the computed-key hook.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.CompoundAccessComposition
open Values Objects CompoundAccess
open GeneratorMeta (V flag num unpack repack guarded)
open Objects.Compound (Operator Binary Actions)
open Flow (Runs)
open Flow.ObjectEffect (normal inspect require prepare lift next)
open ObjectBox (World State)
variable {strict : Bool} {h t : World} {v : V} {r : Objects.Completion V}

variable {sys : Runtime} {obj : V} {part : Observation} {pair : Repetition} {trial : ConversionTrial}

def observe (strict : Bool) (obj : V) (part : Observation) : Code Unit :=
  .read fun h => normal (operation (part.plan strict h obj)) fun value =>
    inspect fun t => decide (value = part.result ∧
      readAt t obj (indexed part.index) = some part.stored ∧
      ObjectBox.lookup t "count" = some part.count)

theorem observation_iff :
    Runs sys (observe strict obj part) h () t ↔ part.Passed strict h obj t := by
  rw [observe,Runs.read_iff,Flow.ObjectEffect.normal_iff]
  have ok : ArithmeticOK (part.plan strict h obj) := fun _ _ _ _ => rfl
  constructor
  · rintro ⟨_,_,ran,seen⟩
    obtain ⟨hit,rfl⟩ := Flow.ObjectEffect.inspect_iff.mp seen
    obtain ⟨rfl,field,count⟩ := of_decide_eq_true hit
    exact ⟨(operation_iff ok).mp ran,field,count⟩
  · rintro ⟨ran,field,count⟩
    exact ⟨_,_,(operation_iff ok).mpr ran,Flow.ObjectEffect.inspect_iff.mpr
      ⟨decide_eq_true ⟨rfl,field,count⟩,rfl⟩⟩

def repeated (strict : Bool) (pair : Repetition) : Code Unit :=
  (Flow.Plan.action (fun h => some (pair.start h)) "literal object").bind fun obj =>
    (observe strict obj pair.first).bind fun _ =>
      (prepare fun x => assignAt strict x obj pair.index pair.value).bind fun _ =>
        observe strict obj pair.second

theorem repeated_iff : Runs sys (repeated strict pair) h () t ↔ pair.Passed strict h t := by
  rw [repeated,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,setup,rest⟩
    obtain ⟨⟨⟩,_,before,writes⟩ := Runs.bind_iff.mp rest
    obtain ⟨⟨⟩,_,assigned,after⟩ := Runs.bind_iff.mp writes
    exact ⟨_,_,_,_,Option.some.inj (Runs.action_iff.mp setup),observation_iff.mp before,
      Flow.ObjectEffect.prepare_iff.mp assigned,observation_iff.mp after⟩
  · rintro ⟨_,_,_,_,setup,before,assigned,after⟩
    exact ⟨_,_,Runs.action_iff.mpr (congrArg some setup),
      Runs.bind_iff.mpr ⟨(),_,observation_iff.mpr before,
        Runs.bind_iff.mpr ⟨(),_,Flow.ObjectEffect.prepare_iff.mpr assigned,
          observation_iff.mpr after⟩⟩⟩

def conversion (strict : Bool) (trial : ConversionTrial) : Code Unit :=
  let (base,plan) := trial.plan strict
  normal (operation plan) fun _ =>
    inspect fun t => decide (ObjectBox.lookup t "count" = some trial.count ∧
      readAt t base (some (GeneratorMeta.key "p")) = some trial.stored)

theorem conversion_iff :
    Runs sys (conversion strict trial) initial () t ↔ trial.Passed strict t := by
  have ok : ArithmeticOK (trial.plan strict).2 := fun _ _ _ _ => rfl
  unfold conversion
  cases eq : trial.plan strict with
  | mk base plan =>
    rw [eq] at ok
    dsimp only
    rw [Flow.ObjectEffect.normal_iff]
    constructor
    · rintro ⟨_,_,ran,seen⟩
      obtain ⟨hit,rfl⟩ := Flow.ObjectEffect.inspect_iff.mp seen
      exact ⟨_,_,_,eq,(operation_iff ok).mp ran,of_decide_eq_true hit⟩
    · rintro ⟨_,_,_,setup,ran,seen⟩
      cases eq.symm.trans setup
      exact ⟨_,_,(operation_iff ok).mpr ran,
        Flow.ObjectEffect.inspect_iff.mpr ⟨decide_eq_true seen,rfl⟩⟩

end JsProof.Test262.CompoundAccessComposition
