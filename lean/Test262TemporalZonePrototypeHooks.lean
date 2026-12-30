import Test262TemporalZonePrototypeRealm

/-!
Bind the projected snapshot, array keys and prototype. Each hypothetical
public read now reaches a getter on the parent with the new object
as receiver. Internal slot reads still return the original epoch.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZonePrototype
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Op Live Ready)
open TemporalPartialAccess (replace Outside)
variable {S : Type} {base w t u v : World Unit} {r : Realm} {f : Family}
  {i j a : ObjectId} {strict : Bool} {k : Key} {ks : List Key} {o : Object}
open TemporalInvalid.Example (ctor box)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved)
variable {s : Site}
open TemporalText (Fresh Returned)
variable {n : Int} {x : Input}

def Hooked (w : World Unit) :=
  ∃ o, w.heap.node 9 = some o ∧ ∀ k ∈ keys, ∃ g, w.heap.node g = some {} ∧
    o.own k = some (updated (native.own k) g)

structure Boot (strict : Bool) (s : Site) (w : World Unit) : Prop where
  original : (world s).heap.node 9 = some native
  table : ∀ k, (Saved 1 native k).map (fun x => x.own IntrinsicOwn.Part.getter.key) =
    (native.own k).map (fun d => (IntrinsicOwn.contents d .getter).map Descriptor.fresh)
  changes : ∃ o u, Installed keys native (world s) o u ∧ w = replace u 9 o
  frame : Outside (world s) 9 w
  home : Available s w
  hooks : Hooked w
  target : Resolved strict (world s).heap 0 9 (.instanceProto "ZonedDateTime")

theorem boot (strict : Bool) (h : FamilyOK s) : ∃ w, Boot strict s w := by
  obtain ⟨o,u,p⟩ := configure (world s) pristine.1 pristine.2.1
  have old : (world s).heap.node 9 = some native := rfl
  have frame := TemporalPartialAccess.replaced p.ext 9 o
  have root := available h (Outside.extend (World.unchanged (world s)) 9)
  refine ⟨_,old,saved 1 native,⟨o,u,p,rfl⟩,frame,available h frame,
    ⟨o,Heap.node_setNode (p.ext.2 _ _ old).1 _,?_⟩,
    TemporalBuiltin.resolved strict (.instanceProto root.zone root.prototype)⟩
  intro k mem
  obtain ⟨g,free,hit,field⟩ := p.inside k mem
  have other : g ≠ 9 := by intro eq; subst g; rw [old] at free; cases free
  exact ⟨g,(Heap.node_setNode_other _ other _).trans hit,field⟩

structure Branded (s : Site) (w : World Unit) (i : ObjectId) (n : Int) : Prop where
  ready : Ready (realm s) w .zonedDateTime i
  slot : w.internal i = some (.zonedUTC n)
  access : ∀ k ∈ keys, ∃ g, w.heap.node g = some {} ∧
    ∀ call, Get call w.heap i k (.object i) 3 (call g (.object i) [] w.heap)

theorem guarded (h : Hooked w) (ext : w.extendsHeap t)
    (ready : Ready (realm s) t .zonedDateTime i) (slot : t.internal i = some (.zonedUTC n)) :
    Branded s t i n := by
  refine ⟨ready,slot,?_⟩
  obtain ⟨_,_,_,_,node⟩ := ready
  obtain ⟨o,base,get⟩ := h
  intro k m
  obtain ⟨g,fn,field⟩ := get k m
  exact ⟨g,(ext.2 _ _ fn).1,
    fun _ => ⟨_,Search.parent node rfl rfl (.own (ext.2 _ _ base).1 field),Objects.Read.getter⟩⟩

structure Started (strict : Bool) (s : Site) (x : Input) (n : Int) (w : World Unit)
    (i : ObjectId) (t : World Unit) : Prop where
  before : Boot strict s w
  ctor : Resolved strict w.heap 0 8 (.ctor "ZonedDateTime")
  valid : x.Valid (.zonedUTC n)
  made : w.Created (realm s).prototype (.zonedUTC n) i t
  slot : Branded s t i n

theorem start (p : Boot strict s w) (ok : x.evaluate = some (.zonedUTC n)) :
    ∃ i t, Started strict s x n w i t ∧ w.extendsHeap t := by
  have valid := TemporalConstruct.valid ok
  obtain ⟨i,t,_,m⟩ := World.created w (realm s).prototype valid.2.2.2
  have ext := m.2.2.2.2.2.2
  have brand : Ready (realm s) t .zonedDateTime i :=
    ⟨_,m.2.2.2.1,rfl,m.1,m.2.2.1⟩
  exact ⟨i,t,⟨p,TemporalBuiltin.resolved strict (.ctor p.home.zone),valid,m,
    guarded p.hooks ext brand m.2.2.2.1⟩,ext⟩

theorem Started.later (p : Started strict s x n w i t) (ext : t.extendsHeap u) :
    Branded s u i n := by
  obtain ⟨_,_,_,_,node⟩ := p.slot.ready
  exact guarded p.before.hooks (World.append p.made.2.2.2.2.2.2 ext)
    (p.slot.ready.preserved ext) ((ext.2 _ _ node).2.trans p.slot.slot)

end JsProof.Test262.TemporalZonePrototype
