import FlowClassStringPatternBorrowObserve

/-! Copy once, then look up the method afresh on every row. The
    same wrapper or Number prototype and saved pattern survive all
    rows, including changes to the pattern's lastIndex. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPatternBorrow.BorrowFlow
open Objects
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World)
open StringScripts.StringFlow (Code V fire fires basic basic_effect)
open RegExpMatch.AccessFlow (path path_effect resolves check_effect checked assign assign_effect assigned)
open PrimitiveHome (key)
open Values (Text Number)

def command (f : Frame) (m : Method) (r : Row) : Code Unit :=
  (lookup f m).bind fun _ =>
    (invokePlan f m r.args).bind fun v =>
      (projection v r.field).bind fun y =>
        (expectation f r.want).bind fun z => expectTrue (ArraySearch.equal .indexOf y z)

theorem command_iff {f m r h t} :
    Flow.Runs machine (command f m r) h () t ↔ Step f m h r t := by
  rw [command,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,u,read,rest⟩
    obtain ⟨v,w,call,tail⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨y,_,seen,next⟩ := Flow.Runs.bind_iff.mp tail
    obtain ⟨z,_,want,done⟩ := Flow.Runs.bind_iff.mp next
    obtain ⟨pass,rfl⟩ := (Confirms.test ..).run.mp done
    obtain ⟨found,rfl⟩ := expectation_iff.mp want
    obtain ⟨actual,rfl⟩ := projection_iff.mp seen
    exact ⟨u,v,y,z,lookup_iff.mp read,invoke_iff.mp call,actual,found,pass⟩
  rintro ⟨u,v,y,z,read,call,actual,found,pass⟩
  exact ⟨(),u,lookup_iff.mpr read,.bind (invoke_iff.mpr call)
    (.bind (projection_iff.mpr ⟨actual,rfl⟩)
      (.bind (expectation_iff.mpr ⟨found,rfl⟩) ((Confirms.test ..).run.mpr ⟨pass,rfl⟩)))⟩

theorem rows_iff {f m h qs t} :
    Flow.Runs machine (Flow.Series.compile (command f m) qs) h () t ↔ Runs f m h qs t := by
  induction qs generalizing h with
  | nil =>
    constructor
    · intro ran; cases ran; exact .done
    intro seen; cases seen; exact .done
  | cons q qs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨u,first,rest⟩
      exact .more (command_iff.mp first) (ih.mp rest)
    intro seen
    cases seen with
    | more head rest => exact ⟨_,command_iff.mpr head,ih.mpr rest⟩

def program (p : Program) : Code Unit :=
  (setup p.method p.input).bind fun f => Flow.Series.compile (command f p.method) p.rows

def Complete (p : Program) :=
  ∃ t, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (program p) initial) (Flow.VM.start (.done ()) t)

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨u,trace⟩
    obtain ⟨f,h,start,rest⟩ := Flow.Runs.bind_iff.mp (Flow.VM.execution_iff.mp trace)
    exact ⟨f,h,u,setup_iff.mp start,rows_iff.mp rest⟩
  rintro ⟨f,h,u,start,rest⟩
  exact ⟨u,Flow.VM.execution_iff.mpr (.bind (setup_iff.mpr start) (rows_iff.mpr rest))⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringPatternBorrow.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringPatternBorrow.BorrowFlow
