import FlowErrorSequenceRealm

/-!
Track the first failed step of each call, distinct thrown objects and
the fields preserved in the heap after both calls. On normal completion
the message and cause getter push their labels in the observed order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorSequenceComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open ErrorTextComposition (Operation)
open ErrorCauseComposition (Ports Models next_eq)
open Objects (Heap ObjectId Key)
open Flow.ObjectEffect (next)
open Values (Text)
open ErrorCause (V causeKey)
open ErrorSequence (Labels Event Store realm ops access onRead before initialAgg)
open GlobalVisibility (varKey)
open ErrorRender (text)
open Objects.ErrorText (messageKey)
variable {h t : Store} {i j : ObjectId} {v : V} {k : Key} {s : Labels}
  {msg options : V} {c : Objects.Completion V}
  {post : Tail Log} {finish : ErrorSequence.Finish Log}

open ErrorSequence (stageOne stopOne stageTwo stopTwo)

def ExceptionSeen (h : Store) (i : ObjectId) (reason : Text) :=
  h.node i = some (ErrorAbrupt.testError reason) ∧
  Trace (AnnexIteration.read (fun _ _ _ m => (.typeError,m)) i
    (varKey "constructor") (.object i) 2) h (.normal (.object ErrorAbrupt.testCtor)) h

theorem exception_iff {reason : Text} :
    ExceptionSeen h i reason ↔ ErrorSequence.Exception h i reason :=
  and_congr Iff.rfl AnnexIteration.read_iff

def Both (s : Labels) :=
  let a := (realm s).nodes.length
  let b := (stageOne s).nodes.length
  let c := (stopOne s).nodes.length
  let d := (stageTwo s).nodes.length
  Trace (run s (text s.message) (.object 21)) (realm s) (.throwValue (.object b)) (stopOne s) ∧
  Trace (run s (text s.message) (.object 25)) (stopOne s) (.throwValue (.object d)) (stopTwo s) ∧
  (stopOne s).extra = [.has] ∧ (stopTwo s).extra = [.has,.read] ∧
  ErrorSequence.Preserved (stopTwo s) a s.message ∧
  ErrorSequence.Preserved (stopTwo s) c s.message ∧
  ExceptionSeen (stopTwo s) b s.first ∧ ExceptionSeen (stopTwo s) d s.second ∧ b ≠ d

theorem both_iff : Both s ↔ ErrorSequence.Both s :=
  and_congr run_iff (and_congr run_iff (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr exception_iff (and_congr exception_iff Iff.rfl)))))))

def InOrder (s : Labels) :=
  let i := (realm s).nodes.length
  let out := ErrorSequence.result s
  Trace (run s (.object 30) (.object 27)) (realm s) (.normal (.object i)) out ∧
  (ErrorSequence.msg s).extra = [.push s.first] ∧ out.extra = [.push s.first,.push s.second] ∧
  Trace (AnnexIteration.read (onRead s) i messageKey (.object i) 1)
    out (.normal (text s.message)) out ∧
  Trace (AnnexIteration.read (onRead s) i causeKey (.object i) 1)
    out (.normal (.object 29)) out ∧
  Trace (AnnexIteration.read (onRead s) 29 messageKey (.object 29) 1)
    out (.normal (text s.cause)) out

theorem order_iff : InOrder s ↔ ErrorSequence.InOrder s :=
  and_congr run_iff (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr AnnexIteration.read_iff
      (and_congr AnnexIteration.read_iff AnnexIteration.read_iff))))

theorem order_steps (ok : Objects.Strings.allowed s.message = true) :
    Trace (ErrorAbruptComposition.initMessage (ops s) (realm s).nodes.length (.object 30))
      (ErrorSequence.allocate (realm s) 4) (.normal ()) (ErrorSequence.msg s) ∧
    Trace ((ports s).has 27 causeKey) (ErrorSequence.msg s) (.normal true) (ErrorSequence.msg s) ∧
    Trace ((ports s).get 27 causeKey) (ErrorSequence.msg s)
      (.normal (.object 29)) (ErrorSequence.secondEvent s) ∧
    Trace (ErrorCauseComposition.define (realm s).nodes.length causeKey (.object 29))
      (ErrorSequence.secondEvent s) (.normal ()) (ErrorSequence.result s) := by
  obtain ⟨yes,seen,_⟩ := ErrorSequence.next_push s
  refine ⟨?_,?_,?_,?_⟩
  · rw [Trace,trace_iff,ErrorAbruptComposition.init_eq]
    exact (ErrorSequence.first_push s ok).2
  · rw [Trace,trace_iff,(models s).has]; exact yes
  · rw [Trace,trace_iff,(models s).get]; exact Objects.get_iff.mp seen
  · rw [Trace,trace_iff,ErrorCauseComposition.define_eq]; rfl

end JsProof.Test262.ErrorSequenceComposition
