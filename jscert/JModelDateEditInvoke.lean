import JModelDateEditWrite
import JModelClockAccess

/-!
A setter lookup runs the ordinary Get operation on the current
receiver. The method is captured before entering the internal slot.
The same program returns the method result and preserves all unrelated
slots even when the selected edit leaves the receiver unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.DateWrite
open Test262 Test262.DateSetter Objects Objects.Dates
open DateRealm (Holds Created)
open DateTable (Table Wrote Read)
open DateStatic (Ready)
open Flow (Runs)
open Flow.Linear (Code machine fetch fetching require require_iff)
variable {S : Type} {r : Table} {fn i j k : ObjectId} {w t u z : World S}
  {e old v out last : Epoch} {m : Method} {ns : List Epoch} {b : Birth}
  {q : DateSetter.Row} {xs ys rows : List DateSetter.Row}

def target (r : Table) (m : Method) : DateRealm.Realm := {r.realm with fn := r.fn m}

theorem method_listed (arity : m.arity ≠ 0) : m.listed = true := by
  cases m with
  | set _ f => cases f <;> first | rfl | exact False.elim (arity rfl)
  | _ => rfl

def invoke (r : Table) (m : Method) (i : ObjectId) (ns : List Epoch) : Code (World S) Epoch :=
  require (m.arity ≠ 0) <| .read fun h =>
    match Flow.Linear.effect (ClockRead.lookup ClockRead.reject m i) h.heap with
    | some (.normal (.object id),_) =>
      require (id = r.fn m) <| fetch (h.internal i) fun v => commit m i v ns
    | _ => .blocked "a callable setter is required"

theorem loaded (path : DateTable.Invoked r m w i) (slot : w.internal i = some e)
    (arity : m.arity ≠ 0) :
    Runs machine (invoke r m i ns) w out t ↔ Runs machine (commit m i e ns) w out t := by
  have all : ClockRead.Allowed (target r m) (m,i) w := ClockRead.allowed.mpr path
  have get := Flow.Linear.runs_iff.mp (all.2 ClockRead.reject)
  rw [invoke,require_iff,and_iff_right arity,Runs.read_iff]
  change Flow.Linear.effect (ClockRead.lookup ClockRead.reject m i) w.heap =
    some (.normal (.object (r.fn m)),w.heap) at get
  rw [get]
  dsimp only
  rw [require_iff,and_iff_right rfl,slot,fetch]

theorem arity (ran : Wrote r m w i ns out t) : m.arity ≠ 0 := by
  cases ran.body with
  | normal _ pos _ _ => exact pos

theorem invoke_iff (pre : Ready r fn w) (obj : Holds r.realm w i e) :
    Runs machine (invoke r m i ns) w out t ↔ Wrote r m w i ns out t := by
  constructor
  · intro ran
    have pos := (require_iff.mp ran).1
    have path := DateTable.invoked pre.table (method_listed pos) obj.node
    have call := (call_iff obj.slot).mp ((loaded path obj.slot pos).mp ran)
    obtain ⟨a,rfl,_⟩ := outcome obj.slot call
    exact ⟨path,call,(a.frame w i).1⟩
  · intro ran
    exact (loaded ran.path obj.slot (arity ran)).mpr ((call_iff obj.slot).mpr ran.body)

theorem after (pre : Ready r fn w) (obj : Holds r.realm w i e)
    (ran : Wrote r m w i ns out t) :
    Ready r fn t ∧ t.heap.node i = some (DateRealm.plain r.realm) ∧
      ∀ j, j ≠ i → t.internal j = w.internal j := by
  obtain ⟨a,rfl,_,_,same⟩ := outcome obj.slot ran.body
  exact ⟨pre.frame ran.frame (pre.table.after (DateTable.Holds.distinct pre.table obj) a),
    by rw [ran.frame]; exact obj.node,same⟩

end JsProof.JSCert.Registered.DateWrite
