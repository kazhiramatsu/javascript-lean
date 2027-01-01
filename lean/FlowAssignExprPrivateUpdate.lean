import FlowAssignExprPrivateInstall

/-!
Keep precise results when the setter can observe them. The arbitrary
case is only admitted when *every* primitive would make PrivateSet fail.
An action that needs a forbidden RHS cannot produce an accepted trace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.CompoundPrivateComposition
open Values Objects CompoundPrivate
open GeneratorMeta (V flag num unpack repack guarded)
open Objects.Compound (Operator Binary Actions)
open Flow (Runs)
open Flow.ObjectEffect (normal inspect require prepare lift next)
open Classes (Address Memory)
variable {h t : HeapState} {p : CompoundPrivate.Program} {a : Address}
  {r : Objects.Completion V}

variable {sys : Runtime} {old : V} {result : ResultKind}

def publish (p : CompoundPrivate.Program) (a : Address) :
    ResultKind → Code (Objects.Completion V)
  | .known d => Flow.AssignExpr.store (Flow.AssignExpr.parts (p.actions a .undef))
      a (.primitive d)
  | .arbitrary => .read fun h => if blocked h a then .done .typeError
      else .blocked "private setter could observe an erased result"

def resume (p : CompoundPrivate.Program) (a : Address) (old : V) : Code (Objects.Completion V) :=
  if p.op.skip old then .done (.normal old)
  else match p.arg with
    | .forbidden _ => .blocked "required forbidden right-hand side"
    | .literal rhs =>
      (Flow.Plan.action (fun h => (operation h a old rhs p.op).map fun v => (v,h))
        "unsupported private assignment arithmetic").bind (publish p a)

def update (p : CompoundPrivate.Program) (a : Address) : Code (Objects.Completion V) :=
  normal (lift fun h => read h a) (resume p a)

theorem publish_iff :
    Runs sys (publish p a result) h r t ↔ store p h a result = some (r,t) := by
  cases result with
  | known d =>
    exact Flow.AssignExpr.stored (a := p.actions a .undef) Flow.AssignExpr.matches_parts
  | arbitrary =>
    rw [publish,Runs.read_iff,store]
    cases hit : blocked h a with
    | false => exact Flow.Effect.Implements.blocked _
    | true => exact Flow.Effect.Implements.done _

theorem erased (ok : Runs sys (publish p a .arbitrary) h r t) :
    blocked h a = true ∧ (.typeError,h) = (r,t) ∧
      ∀ v, write p.member h a (.primitive v) = some (.typeError,h) := by
  obtain ⟨no,result,all⟩ := erased_result (publish_iff.mp ok)
  exact ⟨no,result.symm,all⟩

theorem resume_iff : Runs sys (resume p a old) h r t ↔
    (if p.op.skip old then some (.normal old,h) else do
      let .literal rhs := p.arg | none
      let result ← operation h a old rhs p.op
      store p h a result) = some (r,t) := by
  rw [resume]
  cases skip : p.op.skip old with
  | true => exact Flow.Effect.Implements.done _
  | false =>
    cases arg : p.arg with
    | forbidden => exact Flow.Effect.Implements.blocked _
    | literal rhs =>
      rw [ite_eq_right (by decide),ite_eq_right (by decide),Runs.bind_iff]
      constructor
      · rintro ⟨_,_,op,wrote⟩
        have hit := Runs.action_iff.mp op
        cases val : operation h a old rhs p.op with
        | none => rw [val] at hit; cases hit
        | some v =>
          rw [val] at hit
          cases hit
          exact repack val (publish_iff.mp wrote)
      · intro hit
        obtain ⟨_,val,wrote⟩ := unpack hit
        exact ⟨_,_,Runs.action_iff.mpr (by rw [val]; rfl),publish_iff.mpr wrote⟩

theorem update_iff :
    Runs sys (update p a) h r t ↔ p.evaluate a h = some (r,t) := by
  rw [update,Flow.ObjectEffect.normal_iff,Program.evaluate]
  constructor
  · rintro ⟨_,_,got,ran⟩
    rw [Runs.action_iff.mp got]
    exact resume_iff.mp ran
  · intro ok
    obtain ⟨⟨status,_⟩,got,ran⟩ := unpack ok
    cases status with
    | typeError | throwValue => cases ran
    | normal value => exact ⟨_,_,Runs.action_iff.mpr got,resume_iff.mpr ran⟩

theorem all_choices (ran : Runs sys (update p a) h r t) (choice : Datum) :
    Flow.VM.Trace expansion
      (Flow.VM.start (Flow.AssignExpr.run (p.actions a choice) p.op) h)
      (Flow.VM.start (.done r) t) :=
  Flow.VM.execution_iff.mpr (Flow.AssignExpr.run_iff.mpr (executed (update_iff.mp ran) choice))

end JsProof.Test262.CompoundPrivateComposition
