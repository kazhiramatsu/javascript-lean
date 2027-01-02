import JModelDateSetup

/-!
The receiver is evaluated before the slot check. Fresh objects and arrays
stay in the heap on the error path. Catching TypeError allocates its own
object, with the constructor read in the resulting realm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.DateGate
open Test262 Test262.DateBrand
open Objects Objects.Dates
open DateRealm (Realm Live)
open GeneratorMeta (V key str)
open Flow (Plan Runs System)

variable {Q R : Type} {sys : System Store Q R}
  {w t : Store} {r : Realm} {m : Method} {v : V}
  {strict : Bool} {seed : SymbolId} {args : List V}

variable {x : Receiver} {self : V}

def create (o : Object) : Code Q R V := (fresh o).bind fun i => .done (.object i)

def receiver (r : Realm) (v : V) : Receiver → Code Q R V
  | .scalar d => .done (.primitive d)
  | .saved => .done v
  | .plain => create {prototype := some r.objectProto}
  | .array => create (Arrays.build (some r.arrayProto) 0 [])

theorem received :
    Runs sys (receiver r v x) w self t ↔ Evaluated r w v x self t := by
  constructor
  · intro run
    cases x with
    | scalar d =>
      cases run
      exact .scalar
    | saved =>
      cases run
      exact .saved
    | plain | array =>
      obtain ⟨_,_,first,last⟩ := Runs.bind_iff.mp run
      obtain ⟨rfl,rfl⟩ := fresh_iff.mp first
      cases last
      first | exact .plain | exact .array rfl
  · intro ok
    cases ok with
    | scalar | saved => exact .done
    | plain => exact Runs.bind_iff.mpr ⟨_,_,.read (.write .done),.done⟩
    | array eq =>
      have same : some (Arrays.build (some r.arrayProto) 0 []) = _ := eq
      cases same
      exact Runs.bind_iff.mpr ⟨_,_,.read (.write .done),.done⟩

theorem missing (pre : Bare w v) (run : Runs sys (receiver r v x) w self t) :
    w.extendsHeap t ∧ t.slot self = none := by
  obtain ⟨_,_,ok,kept,absent⟩ := evaluated r x pre
  obtain ⟨rfl,rfl⟩ := Runs.deterministic run (received.mpr ok)
  exact ⟨kept,absent⟩

def exception (r : Realm) : Code Q R Unit :=
  (fresh (DateRealm.errorObject r)).bind fun _ => .done ()

theorem allocated (ok : DateRealm.Caught r w t) :
    Runs sys (exception r) w () t := by
  obtain ⟨i,eq,_⟩ := ok
  cases eq
  exact Runs.bind_iff.mpr ⟨_,_,.read (.write .done),.done⟩

theorem caught (live : Live r m w) (run : Runs sys (exception r) w () t) :
    DateRealm.Caught r w t ∧ w.extendsHeap t := by
  obtain ⟨_,ok,kept⟩ := DateRealm.caught live
  obtain ⟨_,rfl⟩ := Runs.deterministic run (allocated ok)
  exact ⟨ok,kept⟩

end JsProof.JSCert.Registered.DateGate
