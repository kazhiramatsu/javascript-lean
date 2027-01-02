import FlowEvalBuiltinAccess

/-!
The helper writes to eval.length and then compares the readback to
the trial value. A rejected write neither changes the heap nor calls a
restoring setter. The caller performs its own final read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalBuiltinComposition
open Flow.Linear
open AnnexEvalComposition (Trace then_iff bind_iff done_iff unique)
open Objects (Calls ObjectId Key Heap)
open Values (Text)
open GeneratorMeta (V Store num key ascii)
open EvalBuiltin (evalId lengthKey prototypeKey lengthDescriptor builtin world initial saved scopeHeap
  shortened Profile success trial)
variable {h t u : Store} {call : Calls Unit} {i : ObjectId} {k : Key}
  {v : V} {strict : Bool} {profile : Profile} {p : EvalBuiltin.Program}

def reject (call : Calls Unit) (i : ObjectId) (k : Key) (trial : V) : Action :=
  (write call i k trial false).bind fun _ =>
    (AnnexIteration.read call i k (.object i) 1).bind fun
      | .normal v => require (Properties.same v trial = false) (.done ())
      | _ => .blocked "readback failed"

theorem reject_iff {x trial : V} {o : Objects.Object}
    (atNode : h.node i = some o) (own : o.own k = some (.data x false false true)) :
    Trace (reject call i k trial) h () t ↔ Properties.WriteProbe call h i k x trial false t := by
  have set : Objects.Set call h i k trial (.object i) 1 (.normal false,h) :=
    ⟨_,.own atNode own,.readonly⟩
  have get : Objects.Get call h i k (.object i) 1 (.normal x,h) :=
    ⟨_,.own atNode own,.data⟩
  rw [reject,then_iff]
  constructor
  · rintro ⟨m,passed,tail⟩
    cases (unique passed (write_iff.mpr set)).2
    obtain ⟨c,z,read,done⟩ := bind_iff.mp tail
    cases (AnnexIteration.read_iff.mp read).deterministic get
    obtain ⟨no,last⟩ := require_iff.mp (Flow.VM.execution_iff.mp done)
    exact ⟨_,_,set,get,no,.inr ⟨rfl,(Flow.Runs.done_iff.mp last).2.symm⟩⟩
  · rintro ⟨m,value,assign,seen,neq,restore⟩
    cases assign.deterministic set
    cases seen.deterministic get
    obtain ⟨bad,_⟩|⟨_,rfl⟩ := restore
    · cases bad
    exact ⟨_,write_iff.mpr set,bind_iff.mpr
      ⟨_,_,AnnexIteration.read_iff.mpr get,Flow.VM.execution_iff.mpr (require_iff.mpr ⟨neq,.done⟩)⟩⟩

def probe (call : Calls Unit) : Action :=
  (declare "x").bind fun _ =>
    (read call evalId lengthKey 1 (num 1)).bind fun _ =>
      (save call "x" (num 1)).bind fun _ =>
        (reject call evalId lengthKey trial).bind fun _ =>
          read call evalId lengthKey 1 (num 1)

theorem probed (call) : Trace (probe call) initial () (saved "x" (num 1)) := by
  have node : (saved "x" (num 1)).node evalId = some builtin := rfl
  have first : (scopeHeap "x").node evalId = some builtin := rfl
  have own := EvalBuiltin.realm.2.2.1
  have get : Objects.Get call (saved "x" (num 1)) evalId lengthKey (.object evalId)
      1 (.normal (num 1),saved "x" (num 1)) := ⟨_,.own node own,.data⟩
  refine then_iff.mpr ⟨_,created _,then_iff.mpr
    ⟨_,read_iff.mpr ⟨_,.own first own,.data⟩,then_iff.mpr
      ⟨_,stored ..,then_iff.mpr ⟨_,(reject_iff node own).mpr ?_,read_iff.mpr get⟩⟩⟩⟩
  exact ⟨_,_,⟨_,.own node own,.readonly⟩,get,rfl,.inr ⟨rfl,rfl⟩⟩

theorem probed_iff : Trace (probe call) initial () t ↔
    EvalBuiltin.Probed call ∧ t = saved "x" (num 1) :=
  ⟨fun ran => ⟨EvalBuiltin.probed call,(unique ran (probed _)).2⟩,fun ⟨_,eq⟩ => eq.symm ▸ probed _⟩

end JsProof.Test262.EvalBuiltinComposition
