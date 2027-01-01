import FlowDataViewResizeAttempt
import FlowLinearGuard

/-!
Three independent resource decisions cover both resize outcomes
at each source site. The post-state of every checked prefix is the
exact block received by the next call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewResizeComposition
open Objects Objects.Resizable Objects.DataViews Flow.Linear DataViewResize

variable {s : Setup} {b t : Block} {id : ObjectId} {n : Nat} {r strict : Bool} {c : Call}
  {entry : Attempt} {e : Event} {p : DataViewResize.Program} {decision : Schedule}
  {record : DataViewResize.Trace}


def program (p : DataViewResize.Program) (r : Schedule) : Code Block DataViewResize.Trace :=
  (compareResult p.setup p.first r.first).bind fun a =>
    (compareResult p.setup p.second r.second).bind fun b =>
      (attempt p.setup p.last r.last).bind fun c =>
        Flow.Linear.require (caught c = some (chosen p c)) (.done ⟨a,b,c⟩)

theorem program_iff (valid : p.valid = true) :
    Run (program p decision) p.setup.block record t ↔
      Passed p decision record ∧ t = record.last.after := by
  obtain ⟨_,one,two,three⟩ := valid_iff.mp valid
  rw [Run,DataViewFlow.Trace,program,Flow.VM.execution_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨a,m,first,rest⟩
    obtain ⟨aRan,aOK,rfl⟩ := (compare_iff one).mp (Flow.VM.execution_iff.mpr first)
    obtain ⟨b,n,second,rest⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨bRan,bOK,rfl⟩ := (compare_iff two).mp (Flow.VM.execution_iff.mpr second)
    obtain ⟨c,w,last,rest⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨cRan,rfl⟩ := (attempt_iff three).mp (Flow.VM.execution_iff.mpr last)
    obtain ⟨test,done⟩ := require_iff.mp rest
    cases done
    exact ⟨⟨aRan,aOK,bRan,bOK,cRan,test⟩,rfl⟩
  · rintro ⟨ok,rfl⟩
    refine ⟨record.first,record.first.after,Flow.VM.execution_iff.mp
      ((compare_iff one).mpr ⟨ok.first,ok.checked,rfl⟩),Flow.Runs.bind_iff.mpr ?_⟩
    refine ⟨record.second,record.second.after,Flow.VM.execution_iff.mp
      ((compare_iff two).mpr ⟨ok.second,ok.checkedAgain,rfl⟩),Flow.Runs.bind_iff.mpr ?_⟩
    exact ⟨record.last,record.last.after,Flow.VM.execution_iff.mp
      ((attempt_iff three).mpr ⟨ok.last,rfl⟩),require_iff.mpr ⟨ok.raised,.done⟩⟩

theorem frame (valid : p.valid = true)
    (done : Run (program p decision) p.setup.block record t)
    (other : id ≠ bufferId) (i : Nat) :
    t.data id i = p.setup.block.data id i := by
  obtain ⟨ok,rfl⟩ := (program_iff valid).mp done
  exact ok.frame other i

def File (p : DataViewResize.Program) : Prop :=
  p.valid = true ∧ p.tag = Assignments.ascii "function" ∧
    ∀ r, ∃ trace last, Run (program p r) p.setup.block trace last

theorem file_iff : File p ↔ Verified p := by
  constructor
  · rintro ⟨valid,tag,every⟩
    refine ⟨valid,resize_intrinsic.1,tag,(starts (valid_iff.mp valid).1).2.2,fun r => ?_⟩
    obtain ⟨trace,_,done⟩ := every r
    exact ⟨trace,((program_iff valid).mp done).1⟩
  · intro ok
    refine ⟨ok.allowed,ok.function,fun r => ?_⟩
    obtain ⟨trace,pass⟩ := ok.all r
    exact ⟨trace,_,(program_iff ok.allowed).mpr ⟨pass,rfl⟩⟩

theorem check_iff : check p = true ↔ File p := verified_iff.trans file_iff.symm

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ File p

theorem pass_iff {effective : String} :
    Pass strict effective ↔ DataViewResize.Pass strict effective := by
  constructor
  · rintro ⟨a,b,ts,p,lexed,read,done⟩
    exact ⟨a,b,ts,p,lexed,read,file_iff.mp done⟩
  · rintro ⟨a,b,ts,p,lexed,read,done⟩
    exact ⟨a,b,ts,p,lexed,read,file_iff.mpr done⟩

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : DataViewScan.lexCut a b body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨a,b,ts,p,lexedWith _ bind comment tokens strict,parsed,check_iff.mp ok⟩

end JsProof.Test262.DataViewResizeComposition
