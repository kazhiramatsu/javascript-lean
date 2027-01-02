import JModelDateEditExpect

/-!
The return value of the setter and the later getTime result are two
different observations. A comparison can allocate. It cannot silently
replace the receiver between those two observations.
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

theorem time_any : Runs machine (time i) w v t ↔ w.internal i = some v ∧ w = t := by
  cases slot : w.internal i with
  | some prior =>
    rw [time_iff slot]
    exact and_congr ⟨congrArg some,Option.some.inj⟩ Iff.rfl
  | none =>
    rw [time,Runs.read_iff,enter,World.slot,slot]
    exact ⟨(fun bad => by cases bad),fun no => nomatch no.1⟩

def confirm (i : ObjectId) (v : Epoch) : Code (World S) (ObjectId × Epoch) :=
  (time i).bind fun result => require (result = v) <|
    require (result.inRange = true) (.done (i,result))

theorem confirmed (pre : Ready r fn w) (node : w.heap.node i = some (DateRealm.plain r.realm)) :
    Runs machine (confirm i e) w (j,v) t ↔
      i = j ∧ e = v ∧ w = t ∧ Holds r.realm w i e ∧ Read r w i .getTime e e := by
  rw [confirm,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,later⟩
    obtain ⟨hit,rfl⟩ := time_any.mp first
    obtain ⟨rfl,last⟩ := require_iff.mp later
    obtain ⟨valid,done⟩ := require_iff.mp last
    obtain ⟨eq,rfl⟩ := Runs.done_iff.mp done
    cases eq
    have held : Holds r.realm w _ _ := ⟨node,hit,slot_iff.mp valid⟩
    exact ⟨rfl,rfl,rfl,held,DateTable.time pre.table held⟩
  · rintro ⟨rfl,rfl,rfl,held,_⟩
    exact ⟨_,_,time_any.mpr ⟨held.slot,rfl⟩,
      require_iff.mpr ⟨rfl,require_iff.mpr ⟨slot_iff.mpr held.valid,.done⟩⟩⟩

def action (r : Table) (i : ObjectId) (e : Epoch) (q : DateSetter.Row) :
    Code (World S) (ObjectId × Epoch) :=
  (rebind r i e q.reset).bind fun pair =>
    (invoke r q.method pair.1 q.args).bind fun result =>
    (compare r result q.expected).bind fun goal => confirm pair.1 goal

theorem action_iff (pre : Ready r fn w) (obj : Holds r.realm w i e) :
    Runs machine (action r i e q) w (j,v) t ↔ Action r fn w i e q t j v := by
  rw [action,Runs.bind_iff]
  constructor
  · rintro ⟨⟨id,prior⟩,a,boundary,rest⟩
    have reb := (rebind_iff pre).mp boundary
    obtain ⟨ready,held⟩ := bound pre obj reb
    obtain ⟨result,b,call,endCall⟩ := Runs.bind_iff.mp rest
    have wrote := (invoke_iff ready held).mp call
    obtain ⟨active,node,_⟩ := after ready held wrote
    obtain ⟨goal,c,expected,last⟩ := Runs.bind_iff.mp endCall
    have seen := (compare_iff active).mp expected
    have ext := (observed seen).1
    obtain ⟨rfl,rfl,rfl,has,read⟩ :=
      (confirmed (active.preserved ext) (ext.2 _ _ node).1).mp last
    exact ⟨a,prior,b,result,reb,wrote,seen,has,read⟩
  · rintro ⟨a,prior,b,result,reb,wrote,seen,has,read⟩
    obtain ⟨ready,held⟩ := bound pre obj reb
    have active := (after ready held wrote).1
    have rt := active.preserved (observed seen).1
    exact ⟨(j,prior),a,(rebind_iff pre).mpr reb,Runs.bind_iff.mpr
      ⟨result,b,(invoke_iff ready held).mpr wrote,Runs.bind_iff.mpr
        ⟨v,t,(compare_iff active).mpr seen,(confirmed rt has.node).mpr ⟨rfl,rfl,rfl,has,read⟩⟩⟩⟩

end JsProof.JSCert.Registered.DateWrite
