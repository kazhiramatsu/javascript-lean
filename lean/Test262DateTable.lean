import Test262DateInstance
import ObjectDateUpdate

/-!
One prototype serves every read and write, including nested calls.
Check the path at the time of each invocation. A slot update on a
Date instance cannot brand its prototype.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateTable
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

open DateRealm (Realm Live Holds Created)
open TemporalBuiltin (ValueSlot)
open IntrinsicOwn (HasSlot)

structure Table where
  realm : DateRealm.Realm
  fn : Method → ObjectId

structure Ready (r : Table) (w : World S) : Prop where
  base : Live r.realm .getTime w
  time : r.fn .getTime = r.realm.fn
  entries : ∀ m, m.listed = true → ValueSlot w.heap r.realm.proto m.name (r.fn m)
  callable : ∀ m, m.listed = true → r.realm.calls (r.fn m) = true

variable {S : Type} {r : Table} {w t : World S} {i : ObjectId} {e : Epoch}

theorem Ready.preserved (start : Ready r w) (ext : w.extendsHeap t) : Ready r t :=
  ⟨start.base.preserved ext,start.time,
    fun m ok => DateRealm.keeps ext (start.entries m ok),start.callable⟩

def Invoked (r : Table) (m : Method) (w : World S) (i : ObjectId) : Prop :=
  r.realm.calls (r.fn m) = true ∧ ∀ call, Get call w.heap i (key m.name) (.object i) 2
    (.normal (.object (r.fn m)),w.heap)

theorem invoked (ready : Ready r w) {m : Method} (listed : m.listed = true)
    (node : w.heap.node i = some (DateRealm.plain r.realm)) : Invoked r m w i := by
  obtain ⟨_,base,own⟩ := ready.entries m listed
  exact ⟨ready.callable m listed,
    fun _ => ⟨_,Search.parent node rfl rfl (.own base own),.data⟩⟩

theorem Ready.objects (pre : Ready r w) (same : t.heap.nodes = w.heap.nodes)
    (proto : t.internal r.realm.proto = none) : Ready r t := by
  have nodes (i : ObjectId) : t.heap.node i = w.heap.node i := by
    rw [Heap.node,Heap.node,same]
  have keep {i k d} (own : HasSlot w.heap i k d) : HasSlot t.heap i k d := by
    obtain ⟨obj,node,hit⟩ := own
    exact ⟨obj,(nodes i).trans node,hit⟩
  obtain ⟨obj,node,rest⟩ := pre.base.function
  exact ⟨⟨keep pre.base.ctor,keep pre.base.method,⟨obj,(nodes _).trans node,rest⟩,
    keep pre.base.inherited,pre.base.callable,pre.base.invocable,pre.base.instantiable,
    keep pre.base.base,proto⟩,pre.time,fun m h => keep (pre.entries m h),pre.callable⟩

theorem Holds.distinct (pre : Ready r w) (obj : Holds r.realm w i e) :
    r.realm.proto ≠ i := by
  intro eq
  have bad := pre.base.bare
  rw [eq,obj.slot] at bad
  cases bad

theorem Ready.put (pre : Ready r w) (ne : r.realm.proto ≠ i) (e : Epoch) :
    Ready r (w.put i e) :=
  pre.objects rfl ((w.put_other ne _).trans pre.base.bare)

theorem Ready.after (pre : Ready r w) (ne : r.realm.proto ≠ i) (a : Edit) :
    Ready r (a.after w i) :=
  pre.objects (congrArg Heap.nodes (a.frame w i).1)
    (((a.frame w i).2.1 _ ne).trans pre.base.bare)

end JsProof.Test262.DateTable
