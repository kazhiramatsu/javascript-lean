import JModelPipeline
import FlowAsyncClassAllFile
import Test262AsyncClassBare

/-!
A bare class requires no preliminary descriptor mutations. Preserve the
actual instantiated store through launch and both segments at every
division of the phase list. New nodes may be allocated by the calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.BareClient
open Test262 AsyncClassAllComposition
open AsyncClassAll (Phase Machine)
open AsyncClassBare (File)

variable {f : File} {history : List Turn} {last : Machine}

theorem division {xs ys : List Phase}
    (trace : Trace f.program history last) (split : f.program.order = xs ++ ys) :
    ∃ realm first mid,
      AsyncClassAll.instantiate f.kind f.subject = some realm ∧
      f.program.initialize realm = some first ∧
      Segment f.expected first xs mid ∧ Segment f.expected mid ys last ∧
      AsyncClassBare.Frame realm.heap first.active.heap ∧
      AsyncClassBare.Frame first.active.heap mid.active.heap ∧
      AsyncClassBare.Frame mid.active.heap last.active.heap := by
  obtain ⟨first,mid,start,front,back⟩ := trace.cut split
  obtain ⟨realm,make,launch⟩ := AsyncElements.bindSome start
  obtain ⟨h,ready,frame⟩ := AsyncClassBare.started_frame
    (AsyncClassAll.Program.started launch)
  change ∃ events, Classes.Fields.Completes [] realm.heap [] events h at ready
  obtain ⟨events,assembled⟩ := ready
  cases assembled
  exact ⟨realm,first,mid,make,launch,front,back,frame,
    AsyncClassBare.runs_frame (segment_iff.mp front),
    AsyncClassBare.runs_frame (segment_iff.mp back)⟩

def Result (f : File) :=
  ∃ history last, Trace f.program history last ∧
    last.active.slots = f.expected.map some ∧ last.active.reported = some true ∧
    last.active.ledger.queue = [] ∧ last.active.ledger.unhandled = []

theorem outcome : Result f ↔ ∃ last, f.program.Success last := by
  constructor
  · rintro ⟨log,t,run,_⟩
    exact ⟨t,success_iff.mp ⟨log,run⟩⟩
  · rintro ⟨t,ok⟩
    obtain ⟨_,_,_,_,_,slots⟩ := ok.post
    obtain ⟨log,run⟩ := success_iff.mpr ok
    exact ⟨log,t,run,slots⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {mode : Bool} {src : String} :
    AsyncClassBare.Pass mode src ↔
      Accepted sys w AsyncClassAll.lexAll AsyncClassBare.parse mode src Result := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,f,last,lex,parse,ok⟩
    exact ⟨ts,f,lex,parse,outcome.mpr ⟨last,ok⟩⟩
  · rintro ⟨ts,f,lex,parse,h⟩
    obtain ⟨last,ok⟩ := outcome.mp h
    exact ⟨ts,f,last,lex,parse,ok⟩

end JsProof.JSCert.Registered.BareClient
