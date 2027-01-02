import Test262ProtoRealmFacts
import FlowClassOrdinarySet
import FlowLinearGuard

/-!
Run ordinary Get and Set on the actual own prototype descriptor of
the new target. The successful accesses are independent of the call
dispatcher. Primitive and symbol values select the target realm's
intrinsic. Object values keep their own identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.RealmConstructor
open Test262 Test262.ProtoRealm
open GeneratorMeta (V key)
open Flow (Runs)
open Flow.Linear (Code effect machine fetch require require_iff)
variable {s t u : ProtoRealm.World} {actor : Actor} {p : ProtoRealm.Plan}
  {x : String} {c : ProtoRealm.Command} {cs xs ys : List ProtoRealm.Command}
  {es fs gs : List ProtoRealm.Event}

open Flow.OrdinaryAccess (Dispatcher Dispatches)
open Flow.ObjectEffect (atomic lift)
open Objects (Calls)

def fire (call : Calls Unit) : Dispatcher Unit Empty Empty :=
  fun fn receiver args => lift fun h => some (call fn receiver args h)

theorem dispatch (call : Calls Unit) : Dispatches machine (fire call) call :=
  fun _ _ _ => atomic _

def get (call : Calls Unit) :=
  Flow.OrdinaryAccess.get (fire call) 0 (key "prototype") (.object 0) 1

def set (call : Calls Unit) (v : V) :=
  Flow.OrdinaryAccess.set (fire call) 0 (key "prototype") v (.object 0) 1

theorem read (a : Actor) (call : Calls Unit) :
    Runs machine (get call) a.heap (.normal a.current) a.heap :=
  (Flow.OrdinaryAccess.get_iff (dispatch call) ..).mpr (Objects.get_iff.mp (read_target a call))

theorem write (a : Actor) (v : V) (call : Calls Unit) :
    Runs machine (set call v) a.heap (.normal true) (a.update v).heap :=
  (Flow.OrdinaryAccess.set_iff (dispatch call) ..).mpr (Objects.set_iff.mp (update_target a v call))

def silent : Calls Unit := fun _ _ _ h => (.typeError,h)

def changeTarget (a : Actor) (v : V) : Code ProtoRealm.World Unit :=
  match effect (set silent v) a.heap with
  | some (.normal true,_) => .read fun h => .write (h.changed a v) (.done ())
  | _ => .blocked "the prototype was not written"

theorem changed {v : V} :
    Runs machine (changeTarget actor v) s () t ↔ s.changed actor v = t := by
  unfold changeTarget
  rw [Flow.Linear.runs_iff.mp (write actor v silent)]
  exact Runs.read_iff.trans (Runs.write_iff.trans (Runs.done_iff.trans (and_iff_right rfl)))

def select (a : Actor) (base : Intrinsic) : Code ProtoRealm.World Link :=
  match effect (get silent) a.heap with
  | some (.normal (.object id),_) => .done (.supplied id)
  | some (.normal _,_) => .done (.intrinsic a.realm base)
  | _ => .blocked "prototype lookup did not return normally"

theorem select_eq (a : Actor) (base : Intrinsic) :
    select a base = .done (a.choose base) := by
  unfold select
  rw [Flow.Linear.runs_iff.mp (read a silent),Actor.choose]
  cases a.current <;> rfl

theorem select_iff {base : Intrinsic} {parent : Link} (call : Calls Unit) :
    Runs machine (select actor base) s parent t ↔ Select call actor base parent ∧ s = t := by
  rw [select_eq,Runs.done_iff,ProtoRealm.select_iff call]

theorem foreign {v : V} (other : actor.realm = .foreign) (primitive : NonObject v)
    (base wrong : Intrinsic) :
    ¬ Runs machine (select (actor.update v) base) s (.intrinsic .current wrong) t := by
  rw [select_eq,Runs.done_iff]
  exact fun hit => foreign_separate actor other primitive base wrong hit.1

end JsProof.JSCert.Registered.RealmConstructor
