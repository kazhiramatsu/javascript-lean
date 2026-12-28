import Test262DateHook
import Test262DateScalar

/-!
A callback stores its arguments object and this value. Only the length
of the fresh arguments object is read. The receiver is an object, so both
strict and sloppy binding preserve the supplied object identity.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateValue
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

open DateTable (Table Invoked)
open DateRealm (Holds)
open DateStatic (Ready)
open DateHook (Hook bump increment)
open Conversion (Operations)
open ArrayCallback (argumentRecord)
open IntrinsicOwn (Reads)

variable {r : Table} {w t : World Nat} {i f j utc : ObjectId} {e : Epoch}

def record (r : Table) := argumentRecord r.realm.objectProto []

def receive (r : Table) (w : World Nat) := bump (w.push (record r) none)

def operations (r : Table) (j f : ObjectId) (n : Int) : Operations Nat where
  get a i k := get DateHook.inert a i k (.object i) 2
  callable _ v := decide (v = .object f)
  call a v self vs :=
    if v = .object f ∧ self = .object j ∧ vs = [] then
      some (.normal (Epoch.finite n).value,increment (a.allocate (record r)).2)
    else none

structure Captured (r : Table) (w : World Nat) (j f : ObjectId) (n : Int) (t : World Nat) : Prop where
  hook : Hook r w j f
  result : Conversion.Exotic.run (operations r j f n) 0 w.heap (some .number) (.object j) =
    some (.normal (Epoch.finite n).value,t.heap)
  receiver : ∀ box global mode, ArrayCallback.bindThis box global mode w.heap (.object j) =
    some (.object j,w.heap)
  fresh : w.heap.node w.heap.nodes.length = none
  args : t.heap.node w.heap.nodes.length = some (record r)
  length : Reads t.heap w.heap.nodes.length Assign.lengthKey (ArrayCallback.indexValue 0)
  count : t.heap.extra = w.heap.extra + 1

theorem captured (hook : Hook r w j f) (n : Int) :
    Captured r w j f n (receive r w) := by
  obtain ⟨fresh,node,_,_⟩ := World.pushed w (record r) none
  refine ⟨hook,?_,fun _ _ _ => ArrayCallback.object_this,fresh,node,?_,rfl⟩
  · obtain ⟨p,base,missing,parent⟩ := hook.clean
    have no : Get DateHook.inert w.heap j (.symbol 0) (.object j) 2 (.normal .undef,w.heap) :=
      ⟨_,Search.parent hook.node rfl rfl (Search.missing base missing parent),.absent⟩
    have own : Get DateHook.inert w.heap j Conversion.valueOfKey (.object j) 2
        (.normal (.object f),w.heap) :=
      ⟨_,Search.own hook.node (Object.own_put _ _ _),.data⟩
    apply Conversion.Exotic.run_iff.mpr
    refine Conversion.Exotic.FromObject.fallback (method := .undef) (t := w.heap) (get_iff.mp no) rfl ?_
    apply Conversion.Ordinary.immediate
    refine Conversion.Attempts.called (t := w.heap) (v := .object f)
      (out := (.normal (Epoch.finite n).value,(receive r w).heap)) (get_iff.mp own) ?_ ?_
    · exact decide_eq_true rfl
    · unfold operations
      dsimp only
      rw [ite_eq_left ⟨rfl,rfl,rfl⟩]
      rfl
  · exact IntrinsicOwn.reads node (ArrayCallback.argument_length r.realm.objectProto [])

theorem preserved (pre : Ready r utc w) (obj : Holds r.realm w i e) :
    Ready r utc (receive r w) ∧ Holds r.realm (receive r w) i e := by
  obtain ⟨_,_,_,ext⟩ := World.pushed w (record r) none
  have live := pre.preserved ext
  obtain ⟨o,node,attr⟩ := live.slot
  exact ⟨⟨live.table.objects rfl live.table.base.bare,⟨o,node,attr⟩,live.callable⟩,
    ⟨(ext.2 _ _ obj.node).1,(ext.2 _ _ obj.node).2.trans obj.slot,obj.valid⟩⟩

end JsProof.Test262.DateValue
