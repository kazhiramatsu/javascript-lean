import FlowClassSuperStages

/-! Allocation and effects are external parameters. Argument failure
    and an invalid parent stop at different stages. Both precede
    Construct. Only a successful construction can bind this. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Constructor
open SuperCall (Ops Exit Stage)
open Linear (Cell Code emit effect machine runs_iff sequence)

variable {S X E C A V : Type}

variable {ops : Ops S E C A V} {arguments : Command S X E A}
  {construct : C → A → C → Command S X E V}

def Constructs (ops : Ops S E C A V) (construct : C → A → C → Command S X E V) :=
  ∀ fn args target, Models (construct fn args target)
    (fun s => ops.construct s fn args target)

theorem call_effect (args : Models arguments ops.arguments)
    (parent : Constructs ops construct) (target : C) (s : S) (x : X) :
    effect (call ops arguments construct target) (s,x) =
      some (keep x (SuperCall.run ops target s)) := by
  rw [call,stage_effect (primitive_models _),SuperCall.run]
  rcases ops.lookup s with ⟨_|fn,t⟩
  · rfl
  dsimp only
  rw [stage_effect args]
  rcases ops.arguments t with ⟨_|values,u⟩
  · rfl
  dsimp only
  rw [afterArguments]
  cases ops.constructor fn with
  | false => rfl
  | true =>
    rw [ite_eq_left rfl,stage_effect (parent fn values target)]
    rcases ops.construct u fn values target with ⟨_|v,w⟩
    · rfl
    dsimp only
    rw [finish_effect]
    rcases ops.bindThis w v with ⟨_|⟨⟩,b⟩
    · rfl
    dsimp only
    rcases ops.elements b v with ⟨_|⟨⟩,_⟩ <;> rfl

def Trace (code : Program S X E V) (s : S) (x : X) (out : SuperCall.Receipt S E V) :=
  VM.Trace Linear.expansion (VM.start code (s,x))
    (VM.start (.done out.1) (out.2,x))

theorem call_iff (args : Models arguments ops.arguments)
    (parent : Constructs ops construct) {target s x out} :
    Trace (call ops arguments construct target) s x out ↔
      SuperCall.Evaluates ops target s out := by
  rw [Trace,VM.execution_iff,runs_iff,call_effect args parent,← SuperCall.run_iff]
  cases out
  cases SuperCall.run ops target s
  constructor <;> intro eq <;> cases eq <;> rfl

theorem trace_unique {target s x y out other}
    (args : Models arguments ops.arguments) (parent : Constructs ops construct)
    (a : Trace (call ops arguments construct target) s x out)
    (b : Trace (call ops arguments construct target) s y other) : out = other :=
  ((call_iff args parent).mp a).deterministic ((call_iff args parent).mp b)

theorem argument_error (args : Models arguments ops.arguments)
    (parent : Constructs ops construct) {s t u fn e} (ready : ops.lookup s = (.ok fn,t))
    (failed : ops.arguments t = (.error e,u)) (target : C) (x : X) :
    Trace (call ops arguments construct target) s x (.stopped .arguments e,u) :=
  (call_iff args parent).mpr (.arguments ready failed)

end JsProof.Flow.Constructor
