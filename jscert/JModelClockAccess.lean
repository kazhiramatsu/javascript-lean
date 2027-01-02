import JModelClockAllocate
import FlowClassOrdinaryGet
import FlowLinear

/-!
Getter calls are explicit requests. The policy requires that ordinary
Get resolves to the method in this realm for every dispatcher. Execution
performs that lookup and enters the receiver's Date slot. The policy is
erasable, so its proofs never determine how the machine executes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.ClockRead
open Test262 Test262.DateGetter
open Objects Objects.Dates
open DateRealm (Live Holds Created Resolved)
open GeneratorMeta (V key ascii unpack repack)
open Flow (Plan Runs System)
variable {S : Type} {r : DateRealm.Realm} {m base : Method} {i : ObjectId}
  {w t u : World S} {e out : Epoch} {clock : Clock} {env : DateExpr.Env}
  {k : Nat} {now : Int} {q : DateGetter.Row} {xs ys rows : List DateGetter.Row}

abbrev Query := Method × ObjectId
abbrev Code (S A : Type) := Plan (World S) Query Epoch A

def fire (call : Calls S) : Flow.OrdinaryAccess.Dispatcher S Empty Empty :=
  fun fn self args => Flow.ObjectEffect.lift fun h => some (call fn self args h)

theorem dispatch (call : Calls S) :
    Flow.OrdinaryAccess.Dispatches Flow.Linear.machine (fire call) call :=
  fun _ _ _ => Flow.ObjectEffect.atomic _

def lookup (call : Calls S) (m : Method) (i : ObjectId) :=
  Flow.OrdinaryAccess.get (fire call) i (key m.name) (.object i) 2

def Allowed (r : DateRealm.Realm) (q : Query) (w : World S) :=
  r.calls r.fn = true ∧ ∀ call, Runs Flow.Linear.machine (lookup call q.1 q.2)
    w.heap (.normal (.object r.fn)) w.heap

theorem allowed : Allowed r (m,i) w ↔ Resolved r m w i := by
  rw [Allowed,DateRealm.Resolved]
  exact and_congr Iff.rfl (forall_congr' fun call =>
    (Flow.OrdinaryAccess.get_iff (dispatch call) ..).trans Objects.get_iff.symm)

def reject : Objects.Calls S := fun _ _ _ heap => (.typeError,heap)

def enterMethod (m : Method) (i : ObjectId) : Code S Epoch :=
  .read fun h => match enter h (.object i) [] (getter m) with
    | some (.normal answer,after) => .write after (.done answer)
    | _ => .blocked "invalid receiver or unavailable date projection"

def response (r : DateRealm.Realm) (q : Query) : Code S Epoch :=
  .read fun h => match Flow.Linear.effect (lookup reject q.1 q.2) h.heap with
    | some (.normal (.object fn),_) =>
      if fn = r.fn then enterMethod q.1 q.2 else .blocked "unexpected date method"
    | _ => .blocked "a callable date method is required"

def machine (r : DateRealm.Realm) : System (World S) Query Epoch := ⟨response r,Allowed r⟩

theorem enter_iff (slot : w.internal i = some e) :
    Runs (machine r) (enterMethod m i) w out t ↔ readUTC m e = some out ∧ w = t := by
  rw [enterMethod,Runs.read_iff,Dates.accepted slot,getter]
  cases readUTC m e with
  | none => exact ⟨(fun no => by cases no),fun no => nomatch no.1⟩
  | some x =>
    change Runs _ (.write w (.done x)) w out t ↔ _
    rw [Runs.write_iff,Runs.done_iff]
    exact and_congr ⟨congrArg some,Option.some.inj⟩ Iff.rfl

theorem sent (slot : w.internal i = some e) :
    Runs (machine r) (.send (m,i)) w out t ↔
    Resolved r m w i ∧ readUTC m e = some out ∧ w = t := by
  rw [Runs.send_iff]
  change Allowed r (m,i) w ∧ Runs _ (response r (m,i)) w out t ↔ _
  rw [allowed]
  apply and_congr_right
  intro found
  have got := Flow.Linear.runs_iff.mp ((allowed.mpr found).2 reject)
  rw [response,Runs.read_iff,got]
  dsimp only
  rw [ite_eq_left rfl,enter_iff slot]

end JsProof.JSCert.Registered.ClockRead
