import FlowTypedInputCellsImage

/-! The report exposes the original method, callback error identity
and raw write prefix. It carries a VM proof for the same heap and
abstract end state across the entire concrete element roster. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInputCellsComposition
open TypedInputCells
open TypedStaticGate.Id (src)
open TypedInput (request)
open Objects.TypedArrays.Static (End)
open Objects.TypedArrays.ObjectInput (shared)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Factory Features Visits)
open Flow.Linear (Code machine effect sequence fetch require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open GeneratorMeta (V key num)
open ByteConversions (Column)
variable {p : TypedInputCells.Program} {e : Element} {h t : Memory}
  {out : End TypedInputCells.State} {i : Nat} {big : Bool} {cb : Objects.Calls TypedInputCells.State}
open Flow.TypedSequence (Constructed construct_iff)

def result (p : TypedInputCells.Program) (e : Element) (out : End TypedInputCells.State) :
    Code Unit Unit :=
  require (TypedArrayWrite.isBig e = p.big) <|
    require (TypedInputCells.Checked p out) <|
      require (raised p.testError out = true) (.done ())

def Trial (p : TypedInputCells.Program) (h : Memory) (out : End TypedInputCells.State)
    (e : Element) :=
  Trace (prepare p) (initial p) () h ∧
  Constructed (port p.big call) (ops p.big call) e request h out ∧
  Trace (result p e out) () () () ∧
  Image (place p) e out.heap.extra.raw (expected p e)

theorem trial_iff : Trial p h out e ↔ TypedInputCells.Script p h out e := by
  rw [Trial,prepare_iff,construct_iff (models _ _),result,Trace,Flow.VM.execution_iff,
    require_iff,require_iff,require_iff,raised_iff,image_iff]
  exact ⟨fun ⟨seeded,exec,⟨kind,ok,threw,_⟩,writes⟩ =>
    ⟨seeded,kind,exec,fun _ other => other.unique exec,ok,threw,writes⟩,
    fun run => ⟨run.initialized,run.execution,⟨run.kind,run.control,run.exception,.done⟩,run.writes⟩⟩

def Checked (p : TypedInputCells.Program) :=
  ∃ h out, ∀ flags : Features, flags.direct = [Factory.passthrough] ∧
    ∀ half, Visits (Trial p h out) (p.family.elements half)

theorem checked_iff : Checked p ↔ Passed p := by
  unfold Checked Passed
  refine exists_congr fun h => exists_congr fun out => forall_congr' fun flags =>
    and_congr Iff.rfl (forall_congr' fun half => ?_)
  rw [TypedArrayFamily.visits_iff,TypedArrayFamily.visits_iff]
  exact forall_congr' fun _ => forall_congr' fun _ => trial_iff

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedInputCells.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedInputCells.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedInputCellsComposition
