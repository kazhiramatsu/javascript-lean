import Test262DateSetter
import JModelClockAllocate
import FlowClassLinearGuard
import FlowLinearGuard

/-!
Direct construction and Date.UTC followed by construction allocate
the same way. An explicit reset changes the receiver. Retaining a
receiver keeps both its identity and its stored epoch.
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

theorem birth_iff (pre : Ready r fn w) :
    b.eval = some e ↔ Build r fn w b e := by
  refine ⟨fun ok => (built pre ok).1,?_⟩
  intro ok
  cases ok with
  | direct x => exact ClockRead.construct_iff.mpr x
  | utc call _ => exact ClockRead.construct_iff.mpr call.computation

def make (r : Table) (b : Birth) : Code (World S) (ObjectId × Epoch) :=
  fetch b.eval fun e => (ClockRead.allocate r.realm e).bind fun i => .done (i,e)

theorem new_iff (pre : Ready r fn w) :
    Runs machine (make r b) w (i,e) t ↔ New r fn w b i e t := by
  rw [make,fetching]
  constructor
  · rintro ⟨v,ev,rest⟩
    obtain ⟨_,_,one,done⟩ := Runs.bind_iff.mp rest
    obtain ⟨eq,rfl⟩ := Runs.done_iff.mp done
    cases eq
    exact ⟨(birth_iff pre).mp ev,(ClockRead.allocated pre.table.base (built pre ev).2).mp one⟩
  · intro ok
    exact ⟨e,(birth_iff pre).mpr ok.evaluate,Runs.bind_iff.mpr
      ⟨i,t,(ClockRead.allocated pre.table.base ok.allocate.holds.valid).mpr ok.allocate,.done⟩⟩

def rebind (r : Table) (i : ObjectId) (e : Epoch) :
    Option Birth → Code (World S) (ObjectId × Epoch)
  | none => .done (i,e)
  | some birth => make r birth

theorem rebind_iff {b : Option Birth} (pre : Ready r fn w) :
    Runs machine (rebind r i e b) w (j,v) t ↔ Rebound r fn w i e b t j v := by
  cases b with
  | none =>
    rw [rebind,Runs.done_iff]
    exact ⟨fun ⟨eq,same⟩ => by cases eq; cases same; exact .retained,
      fun ok => by cases ok; exact ⟨rfl,rfl⟩⟩
  | some birth =>
    rw [rebind,new_iff pre]
    exact ⟨Rebound.replaced,fun ok => by cases ok with | replaced made => exact made⟩

theorem bound {b : Option Birth} (pre : Ready r fn w) (obj : Holds r.realm w i e)
    (ok : Rebound r fn w i e b t j v) : Ready r fn t ∧ Holds r.realm t j v := by
  cases ok with
  | retained => exact ⟨pre,obj⟩
  | replaced made => exact ⟨pre.preserved made.allocate.extendsOld,made.allocate.holds⟩

theorem slot_iff : e.inRange = true ↔ e.Valid := by
  refine ⟨Epoch.valid,?_⟩
  cases e with
  | invalid => exact fun _ => rfl
  | finite => rw [Epoch.inRange,Epoch.Valid]; exact decide_eq_true

def time (i : ObjectId) : Code (World S) Epoch :=
  .read fun h => match enter h (.object i) [] (getter .getTime) with
    | some (.normal answer,after) => .write after (.done answer)
    | _ => .blocked "getTime requires a live date"

theorem time_iff (slot : w.internal i = some e) :
    Runs machine (time i) w v t ↔ e = v ∧ w = t := by
  rw [time,Runs.read_iff,Dates.accepted slot,getter,readUTC]
  exact Runs.write_iff.trans Runs.done_iff

end JsProof.JSCert.Registered.DateWrite
