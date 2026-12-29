import Test262TemporalDurationRejectData

/-!
Objects, empty arrays and arrow functions have different prototype
chains. Check the actual inherited Get all the way to the end of the
chain. A duration property supplied by any prototype rules out this
pristine-realm proof.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalDurationReject
open Objects Objects.Temporal
open Values (Text)
open TemporalInvalid (Realm Site Fixture Ready Live)
open GeneratorMeta (ascii key V)
open TemporalTypes (Part durationKeys Clean Global Fault TypeErrorInfo)

def Link (r : Realm) (w : World S) (p : ObjectId) :=
  ∃ o, w.heap.node p = some o ∧ o.prototype = some r.objectProto ∧ ∀ k : Part, o.own k.key = none

structure Pristine (r : Realm) (fn : ObjectId) (w : World S) : Prop where
  object : Clean r w
  array : Link r w r.arrayProto
  function : Link r w fn

variable {S : Type} {r : Realm} {w t : World S} {s : Site} {e : TypeErrorInfo} {fn i j : ObjectId} {a : Shape}

theorem Link.preserved (h : Link r w i) (ext : w.extendsHeap t) : Link r t i := by
  obtain ⟨o,node,rest⟩ := h
  exact ⟨o,(ext.2 _ _ node).1,rest⟩

theorem Pristine.preserved (h : Pristine r fn w) (ext : w.extendsHeap t) :
    Pristine r fn t :=
  ⟨h.object.preserved ext,h.array.preserved ext,h.function.preserved ext⟩

def Stored (r : Realm) (fn : ObjectId) (w : World S) (a : Shape) (j : ObjectId) :=
  w.heap.node j = some (build r fn a) ∧ w.internal j = none

theorem Stored.preserved (h : Stored r fn w a j) (ext : w.extendsHeap t) :
    Stored r fn t a j :=
  ⟨(ext.2 _ _ h.1).1,(ext.2 _ _ h.1).2.trans h.2⟩

def Made (r : Realm) (fn : ObjectId) (w : World S) (a : Shape) (j : ObjectId) (t : World S) :=
  w.heap.node j = none ∧ j = w.heap.nodes.length ∧ t = w.push (build r fn a) none

theorem make (r : Realm) (fn : ObjectId) (w : World S) (a : Shape) :
    ∃ j t, Made r fn w a j t ∧ Stored r fn t a j ∧ w.extendsHeap t := by
  obtain ⟨fresh,node,slot,ext⟩ := World.push_state w (build r fn a) none
  exact ⟨_,_,⟨fresh,rfl,rfl⟩,⟨node,slot⟩,ext⟩

def value : Option Scalar → V
  | some v => v.value
  | none => .undef

def ReadAt (w : World S) (j : ObjectId) (k : Part) (v : Option Scalar) :=
  ∀ call, Get call w.heap j k.key (.object j) 3 (.normal (value v),w.heap)

theorem absent {p : ObjectId} {o : Object} {k : Part}
    (h : w.heap.node j = some o) (missing : o.own k.key = none)
    (next : o.prototype = some p) (link : Link r w p) (clean : Clean r w) :
    ReadAt w j k none := by
  obtain ⟨mid,node,parent,lacks⟩ := link
  obtain ⟨base,last,stop,empty⟩ := clean
  exact fun _ => ⟨_,Search.parent h missing next (.parent node (lacks k) parent
    (.missing last (empty k) stop)),Objects.Read.absent⟩

theorem read (h : Stored r fn w a j) (clean : Pristine r fn w) (k : Part) :
    ReadAt w j k (get k a.fields) := by
  cases a with
  | array => exact absent h.1 (no_own_array _ _ _) rfl clean.array clean.object
  | arrow => exact absent h.1 (no_own_arrow _ _ _) rfl clean.function clean.object
  | literal xs =>
    change ReadAt w j k (get k xs)
    have prop := own k r xs
    cases hit : get k xs with
    | some v =>
      rw [hit] at prop
      exact fun _ => ⟨_,Search.own h.1 prop,Objects.Read.data⟩
    | none =>
      rw [hit] at prop
      obtain ⟨base,last,stop,empty⟩ := clean.object
      exact fun _ => ⟨_,Search.parent h.1 prop (parent r xs) (.missing last (empty k) stop),
        Objects.Read.absent⟩

end JsProof.Test262.TemporalDurationReject
