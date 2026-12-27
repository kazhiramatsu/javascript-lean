import Test262AsyncPromiseInputsArray

/-!
The observation point is the original observer job. Later writes are kept on a thrown assertion. A direct client reports an error and returns on its first failing guard.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseInputs
open Async (Outcome bind_some)
open AsyncPromiseOrder (State)
open PromiseMethod (World Segment)

def Client.direct : Client → Bool
  | .inspect _ _ _ direct => direct
  | .pending => false

def announced (w : World) (message : Values.Text) : Outcome × World :=
  (Async.unitResult,w.report (.scalar (.text message)))

def onFailure (w : World) : Option Values.Text → Outcome × World
  | none => PromiseMethod.failed w
  | some message => announced w message

def onSuccess (w : World) : Option Values.Text → World
  | none => w.check true
  | some _ => w

def inspectBody (o : Origin) (s : State) (r : Outcome) (direct : Bool) (w : World) :
    List Assertion → Option (Outcome × World)
  | [] => some (Async.unitResult,if direct then w.report Async.undef else w)
  | a::rest => do
    if ← inspect o s r a.probe then
      inspectBody o s r direct (onSuccess w a.complaint) rest
    else return onFailure w a.complaint

def other (s : State) (r : Outcome) : Alternative → Outcome × World
  | .absent => (r,s.world)
  | .throws =>
    (.rejected (.testError s.world.nextObject),
      {s.world.log (.argumentCount 1) with nextObject := s.world.nextObject+1})
  | .complain message => announced (s.world.log (.argumentCount 1)) message

def observer (o : Origin) (s : State) (r : Outcome) : Client → Option (Outcome × World)
  | .pending => some (other s r .throws)
  | .inspect rejection tests alt direct =>
    if r.isRejection = rejection then
      inspectBody o s r direct (s.world.log (.argumentCount 1)) tests
    else some (other s r alt)

def watch (f : File) (c : Context) (s : State) (r : Outcome) : Option World := do
  let (answer,t) ← observer c.origin s r f.client
  t.attempt c.watcher answer

variable {s : State} {o : Origin} {r out : Outcome} {direct : Bool} {tests : List Assertion}
  {a b : World} {f : File} {c : Context}

theorem stop_on_failure {test : Assertion}
    (bad : inspect o s r test.probe = some false) :
    inspectBody o s r direct a (test::tests) = some (onFailure a test.complaint) := by
  rw [inspectBody,bad]
  rfl

theorem inspect_effect (ok : inspectBody o s r direct a tests = some (out,b)) :
    Segment a b := by
  induction tests generalizing a with
  | nil =>
    cases direct with
    | false => cases ok; exact .refl _
    | true => cases ok; exact Segment.report _ _
  | cons test rest ih =>
    rw [inspectBody] at ok
    obtain ⟨valid,_,ok⟩ := bind_some ok
    have success : Segment a (onSuccess a test.complaint) := by
      cases test.complaint
      · exact Segment.check _ _
      · exact .refl _
    cases valid with
    | true => exact success.trans (ih ok)
    | false =>
      have failed : onFailure a test.complaint = (out,b) := Option.some.inj ok
      cases tag : test.complaint with
      | none =>
        rw [tag] at failed
        cases failed
        exact (Segment.check _ false).trans (Segment.object _)
      | some message =>
        rw [tag] at failed
        cases failed
        exact Segment.report _ _

theorem other_effect {alt : Alternative} (ok : other s r alt = (out,b)) : Segment s.world b := by
  have count := Segment.log s.world (.argumentCount 1) rfl (fun _ => rfl)
  cases alt with
  | absent => cases ok; exact .refl _
  | throws => cases ok; exact count.trans (Segment.object _)
  | complain => cases ok; exact count.trans (Segment.report _ _)

theorem observer_effect {client : Client} (ok : observer o s r client = some (out,b)) :
    Segment s.world b := by
  cases client with
  | pending => exact other_effect (alt := .throws) (r := r) (out := out) (Option.some.inj ok)
  | inspect rejection tests alt direct =>
    rw [observer] at ok
    by_cases arm : r.isRejection = rejection
    · simp only [arm, ↓reduceIte] at ok
      exact (Segment.log s.world (.argumentCount 1) rfl (fun _ => rfl)).trans (inspect_effect ok)
    · simp only [arm, ↓reduceIte] at ok
      exact other_effect (alt := alt) (r := r) (out := out) (Option.some.inj ok)

theorem watch_effect (ok : watch f c s r = some b) : Segment s.world b := by
  unfold watch at ok
  obtain ⟨⟨_,_⟩,body,ok⟩ := bind_some ok
  exact (observer_effect body).trans (Segment.attempt ok)

theorem watch_rejected {exception : Async.Value}
    (raised : observer c.origin s r f.client = some (.rejected exception,b)) :
    watch f c s r = b.attempt c.watcher (.rejected exception) := by
  rw [watch,raised]
  rfl

end JsProof.Test262.AsyncPromiseInputs
