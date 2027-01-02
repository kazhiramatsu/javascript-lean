import JModelDateEditAction

/-!
A row preserves the contents and internal slots of all earlier objects
except the active receiver. After a reset even the old receiver is
protected. Allocations for comparison dates are counted separately.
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

variable {id : ObjectId} {o : Objects.Object}

def replaced : Option Birth → Nat
  | none => 0
  | some _ => 1

def cost (q : DateSetter.Row) := replaced q.reset + allocations q.expected

theorem fresh_or_same {b : Option Birth} (reb : Rebound r fn w i e b t j v) :
    w.extendsHeap t ∧ t.heap.nodes.length = w.heap.nodes.length + replaced b ∧
    (b = none ∧ j = i ∨ b.isSome = true ∧ j = w.heap.nodes.length ∧ w.heap.node j = none) := by
  cases reb with
  | retained => exact ⟨World.refl _,rfl,.inl ⟨rfl,rfl⟩⟩
  | replaced made =>
    exact ⟨made.allocate.extendsOld,by rw [made.allocate.alloc,ClockRead.grow]; rfl,
      .inr ⟨rfl,ClockRead.identity made.allocate,made.allocate.fresh⟩⟩

theorem ready (pre : Ready r fn w) (obj : Holds r.realm w i e)
    (step : Action r fn w i e q t j v) :
    Ready r fn t ∧ Holds r.realm t j v ∧ t.heap.nodes.length = w.heap.nodes.length + cost q := by
  obtain ⟨a,prior,b,result,reb,wrote,seen,has,_⟩ := step
  obtain ⟨ra,held⟩ := bound pre obj reb
  have rb := (after ra held wrote).1
  obtain ⟨ext,len⟩ := observed seen
  exact ⟨rb.preserved ext,has,by
    rw [len,wrote.frame,(fresh_or_same reb).2.1,Nat.add_assoc,cost]⟩

theorem frame (pre : Ready r fn w) (obj : Holds r.realm w i e)
    (step : Action r fn w i e q t j v) (node : w.heap.node id = some o)
    (safe : id ≠ i ∨ q.reset.isSome = true) :
    t.heap.node id = some o ∧ t.internal id = w.internal id ∧ id ≠ j := by
  obtain ⟨a,prior,b,result,reb,wrote,seen,_,_⟩ := step
  obtain ⟨ext,_,change⟩ := fresh_or_same reb
  have ne : id ≠ j := by
    intro eq
    cases change with
    | inl same =>
      rcases safe with ne | explicit
      · exact ne (eq.trans same.2)
      · rw [same.1] at explicit; cases explicit
    | inr fresh =>
      rw [eq,fresh.2.2] at node
      cases node
  obtain ⟨ra,held⟩ := bound pre obj reb
  obtain ⟨was,saved⟩ := ext.2 _ _ node
  have atB : b.heap.node id = some o := by rw [wrote.frame];exact was
  have localSlot := (after ra held wrote).2.2 id ne
  obtain ⟨actual,slot⟩ := (observed seen).1.2 id o atB
  exact ⟨actual,slot.trans (localSlot.trans saved),ne⟩

end JsProof.JSCert.Registered.DateWrite
