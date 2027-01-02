import JModelDateEditInvoke

/-!
Expected values are expressions, too. A comparison may allocate another
date and call getTime on it. This new allocation must leave the mutated
subject reachable, with its actual internal value.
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

variable {x : DateSetter.Expected} {p : Parts}

def compare (r : Table) (out : Epoch) : DateSetter.Expected → Code (World S) Epoch
  | .literals result stored => require (out = result) (.done stored)
  | .staticTime p => require (Dates.Input.eval (.fields p) = some out) (.done out)
  | .instance b =>
    (make r b).bind fun pair =>
      (time pair.1).bind fun actual => require (out = actual) (.done actual)

theorem instance_iff (pre : Ready r fn w) :
    Runs machine (compare r out (.instance b)) w v t ↔
      ∃ j, New r fn w b j out t ∧ Read r t j .getTime out out ∧ v = out := by
  rw [compare,Runs.bind_iff]
  constructor
  · rintro ⟨⟨j,e⟩,a,first,more⟩
    have built := (new_iff pre).mp first
    have later := pre.preserved built.allocate.extendsOld
    obtain ⟨_,_,read,rest⟩ := Runs.bind_iff.mp more
    obtain ⟨rfl,rfl⟩ := (time_iff built.allocate.holds.slot).mp read
    obtain ⟨rfl,done⟩ := require_iff.mp rest
    obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp done
    exact ⟨j,built,DateTable.time later.table built.allocate.holds,rfl⟩
  · rintro ⟨j,built,_,rfl⟩
    exact ⟨(j,v),t,(new_iff pre).mpr built,Runs.bind_iff.mpr
      ⟨v,t,(time_iff built.allocate.holds.slot).mpr ⟨rfl,rfl⟩,require_iff.mpr ⟨rfl,.done⟩⟩⟩

theorem compare_iff (pre : Ready r fn w) :
    Runs machine (compare r out x) w v t ↔ Computed r fn w x out v t := by
  cases x with
  | literals result stored =>
    rw [compare,require_iff,Runs.done_iff]
    exact ⟨fun ⟨a,b,c⟩ => by cases a; cases b; cases c; exact .literals,
      fun ok => by cases ok; exact ⟨rfl,rfl,rfl⟩⟩
  | staticTime p =>
    rw [compare,require_iff,Runs.done_iff]
    constructor
    · rintro ⟨ev,rfl,rfl⟩
      exact .staticTime (DateStatic.called pre ev)
    · intro ok
      cases ok with
      | staticTime call => exact ⟨ClockRead.construct_iff.mpr call.computation,rfl,rfl⟩
  | «instance» b =>
    rw [instance_iff pre]
    constructor
    · rintro ⟨_,made,read,rfl⟩
      exact .instance made read
    · intro ok
      cases ok with
      | «instance» made read => exact ⟨_,made,read,rfl⟩

def allocations : DateSetter.Expected → Nat
  | .instance _ => 1
  | _ => 0

theorem observed (ran : Computed r fn w x out v t) :
    w.extendsHeap t ∧ t.heap.nodes.length = w.heap.nodes.length + allocations x := by
  cases ran with
  | literals | staticTime => exact ⟨World.refl _,rfl⟩
  | «instance» made _ =>
    exact ⟨made.allocate.extendsOld,by rw [made.allocate.alloc,ClockRead.grow]; rfl⟩

end JsProof.JSCert.Registered.DateWrite
