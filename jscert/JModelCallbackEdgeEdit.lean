import JModelArrayMethods
import Test262ArrayEdge

/-!
The edit branch uses a range or end-operation schedule. For a caught
push failure, we also recover a normal prefix, the failed action, and
the precise state visible even if further actions had been scheduled.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.CallbackEdge
open Test262 Test262.ArrayEdge Flow
open IteratorCells (Memory)
open IteratorCells.Id (source)
variable {p : Edit} {h z : Memory} {v : Objects.Completion Objects.Value}

def editCode (p : Edit) : Linear.Code Memory (Objects.Completion Objects.Value) :=
  match p.range with
  | some m => RangeSchedule.invoke (ArrayMethods.range rangeOps) ⟨m,.object source,p.args⟩ 16
  | none => EditSchedule.invoke (ArrayMethods.edit editOps) (push source p.args) 16

theorem editCode_iff :
    VM.Trace Linear.expansion (VM.start (editCode p) h) (VM.start (.done v) z) ↔
      p.Edited h (v,z) := by
  rw [← executed_iff,editCode,Edit.execute]
  cases p.range with
  | none => exact Effect.Implements.trace (EditSchedule.invoke_iff (ArrayMethods.edit_ok _) _ _)
  | some => exact Effect.Implements.trace (RangeSchedule.invoke_iff (ArrayMethods.range_ok _) _ _)

def Commits (p : Edit) (h z : Memory) :=
  ∃ pre a rest live,
    Objects.ArrayEdit.placements source p.size p.args ++ [.resize source (p.size+p.args.length)] =
      pre ++ a :: rest ∧
    VM.Trace Linear.expansion
      (VM.start (EditSchedule.walk (ArrayMethods.edit editOps) pre) h)
      (VM.start (.done ⟨.normal (),live,pre⟩) live) ∧
    VM.Trace Linear.expansion
      (VM.start (EditSchedule.action (ArrayMethods.edit editOps) a) live)
      (VM.start (.done .typeError) z) ∧
    ∀ suffix, VM.Trace Linear.expansion
      (VM.start (EditSchedule.walk (ArrayMethods.edit editOps) (pre ++ a :: suffix)) h)
      (VM.start (.done ⟨.typeError,z,pre ++ [a]⟩) z)

theorem commits (ok : p.Complete z) (start : p.setup = some h) (kind : p.range = none) :
    Commits p h z := by
  obtain ⟨_,pre,a,rest,live,init,order,prior,hit⟩ := push_commits ok kind
  cases Option.some.inj (init.symm.trans start)
  have hooks := ArrayMethods.edit_ok (sys := Linear.machine) editOps
  have before := EditSchedule.forward hooks prior
  have fail := (EditSchedule.action_iff hooks a).mpr hit
  exact ⟨pre,a,rest,live,order,VM.execution_iff.mpr before,VM.execution_iff.mpr fail,
    fun suffix => VM.execution_iff.mpr (EditSchedule.failure hooks before fail
      (fun impossible => nomatch impossible) suffix)⟩

def Edited (p : Edit) (z : Memory) :=
  ∃ h v, p.setup = some h ∧ p.begin h = true ∧
    VM.Trace Linear.expansion (VM.start (editCode p) h) (VM.start (.done v) z) ∧
    p.accepts (v,z) = true ∧ (p.range = none → Commits p h z)

theorem edited_iff : Edited p z ↔ p.Complete z := by
  constructor
  · rintro ⟨h,v,start,ready,run,seen,_⟩
    exact ⟨h,(v,z),start,ready,editCode_iff.mp run,seen,rfl⟩
  · intro ok
    obtain ⟨h,⟨v,t⟩,start,ready,run,seen,eq⟩ := ok
    change t = z at eq
    subst t
    exact ⟨h,v,start,ready,editCode_iff.mpr run,seen,commits
      ⟨h,(v,z),start,ready,run,seen,rfl⟩ start⟩

end JsProof.JSCert.Registered.CallbackEdge
