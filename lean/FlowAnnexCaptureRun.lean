import FlowAnnexCaptureTrace

/-!
An initial call through the current binding is followed by release of
the caller environment, a second call through the saved snapshot,
a current-value observation and a final call through the exported path.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexCaptureComposition
open Objects Flow.Linear
open AnnexEval (State Home V Form Literal Block)
open AnnexCapture (Frame)
open GeneratorMeta (num key str ascii)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {s t u : State} {v r q : V} {strict : Bool} {x y z : Frame} {n i : Nat}
  {p : AnnexCapture.Program} {h : Home} {b : Block}


open AnnexCapture (bump release Steps)
variable {op : Code Frame V}

def once (p : AnnexCapture.Program) : Code Frame Unit :=
  (applyRef p.assigned (receiver p.home)).bind fun _ =>
    .read fun x => .write (release p.home x) (.done ())

theorem once_iff :
    Trace (once p) x () z ↔ ∃ a, (∃ fn value, AnnexEval.get x.state p.home .f = some fn ∧
      AnnexCapture.Called p.assigned fn x value a) ∧ z = release p.home a := by
  rw [once,bind_iff]
  constructor
  · rintro ⟨value,a,run,retired⟩
    obtain ⟨_,read,called⟩ := (apply_iff (receiver_reads _)).mp run
    exact ⟨a,⟨_,value,read,called⟩,(Option.some.inj (store_trace.mp retired)).symm⟩
  · rintro ⟨a,⟨fn,value,read,called⟩,rfl⟩
    exact ⟨value,a,(apply_iff (receiver_reads _)).mpr ⟨fn,read,called⟩,store_trace.mpr rfl⟩

def verify (op : Code Frame V) (expected : V) : Code Frame Unit :=
  (inspect op expected).bind fun _ =>
    .read fun x => .write (bump x) (.done ())

theorem verify_iff :
    Trace (verify op v) x () z ↔ ∃ y, Trace op x v y ∧ z = bump y := by
  rw [verify,then_iff]
  apply exists_congr
  intro y
  rw [inspect_iff]
  exact and_congr_right fun _ => ⟨fun h => (Option.some.inj (store_trace.mp h)).symm,
    fun eq => by cases eq;exact store_trace.mpr rfl⟩

def execute (p : AnnexCapture.Program) : Code Frame Unit :=
  (once p).bind fun _ =>
    (verify (applyRef p.assigned (saved "initialBV")) p.first.value).bind fun _ =>
      (verify (saved "currentBV") p.current.value).bind fun _ =>
        verify (applyRef p.assigned (exported p.home)) p.last.value

theorem execute_iff : Trace (execute p) x () z ↔ ∃ a b c, Steps p x a b c ∧ z = bump c := by
  rw [execute,then_iff]
  constructor
  · rintro ⟨_,first,more⟩
    obtain ⟨a,init,rfl⟩ := once_iff.mp first
    obtain ⟨_,second,rest⟩ := then_iff.mp more
    obtain ⟨b,next,rfl⟩ := verify_iff.mp second
    obtain ⟨_,check,last⟩ := then_iff.mp rest
    obtain ⟨_,read,rfl⟩ := verify_iff.mp check
    obtain ⟨now,rfl⟩ := (saved_reads ..).mp read
    obtain ⟨c,third,rfl⟩ := verify_iff.mp last
    exact ⟨a,b,c,⟨init,(apply_iff (saved_reads _)).mp next,now,
      (apply_iff (exported_reads _)).mp third⟩,rfl⟩
  · rintro ⟨a,b,c,ok,rfl⟩
    exact ⟨_,once_iff.mpr ⟨a,ok.first,rfl⟩,
      then_iff.mpr ⟨_,verify_iff.mpr ⟨b,(apply_iff (saved_reads _)).mpr ok.second,rfl⟩,
        then_iff.mpr ⟨_,verify_iff.mpr ⟨_,(saved_reads ..).mpr ⟨ok.current,rfl⟩,rfl⟩,
          verify_iff.mpr ⟨c,(apply_iff (exported_reads _)).mpr ok.third,rfl⟩⟩⟩⟩

def run (p : AnnexCapture.Program) := (start p).bind fun _ => execute p

theorem run_iff : Trace (run p) x () z ↔ AnnexCapture.Runs p z := by
  rw [run,then_iff]
  constructor
  · rintro ⟨_,ok,acts⟩
    obtain ⟨_,_,_,entry⟩ := start_iff.mp ok
    obtain ⟨_,_,_,steps,eq⟩ := execute_iff.mp acts
    exact ⟨_,_,_,_,_,_,_,entry,steps,eq⟩
  · rintro ⟨_,_,_,_,_,_,_,entry,steps,eq⟩
    exact ⟨_,start_iff.mpr ⟨_,_,_,entry⟩,execute_iff.mpr ⟨_,_,_,steps,eq⟩⟩

end JsProof.Test262.AnnexCaptureComposition
