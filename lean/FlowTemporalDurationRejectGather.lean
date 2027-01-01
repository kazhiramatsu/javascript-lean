import FlowTemporalDurationRejectInvoke
import FlowTemporalTablesChoice

/-!
Prepare every shape before allocating the array and starting iteration.
Every identity passed to a callback belongs to the original object list
and stays valid through the last observation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationRejectComposition
open Objects Objects.Temporal TemporalDurationReject
open Values (Text Number)
open TemporalInvalid (Realm Site Fixture Ready Live)
open GeneratorMeta (ascii key V)
open TemporalTypes (Part durationKeys Clean Global Fault TypeErrorInfo)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u z m : World S} {r : Realm} {e : TypeErrorInfo}
  {i j fn : ObjectId} {strict : Bool} {f : Fault} {c : TemporalDurationReject.Call}
  {xs ys : Fields} {ks : List Part} {k : Part} {x : V} {v : Option Scalar} {d : Duration}
  {a : Shape} {arg : Argument} {opt : Option Text} {p : TemporalDurationReject.Program}

open TemporalTables (each each_iff each_preserves)
variable {shapes : List Shape} {items : List Item}

def gather (r : Realm) (fn : ObjectId) : List Shape → Code S (List Item)
  | [] => .done []
  | a :: rest => (allocateShape r fn a).bind fun j =>
    (gather r fn rest).bind fun items => .done (⟨a,j⟩::items)

theorem gather_iff : Runs sys (gather r fn shapes) w items t ↔ Gather r fn w shapes items t := by
  induction shapes generalizing w items with
  | nil =>
    rw [gather]
    exact ⟨fun ok => (by cases ok; exact .nil),fun h => by cases h; exact .done⟩
  | cons a rest ih =>
    rw [gather,Runs.bind_iff]
    constructor
    · rintro ⟨_,_,alloc,more⟩
      obtain ⟨_,_,calls,done⟩ := Runs.bind_iff.mp more
      cases done
      exact .more (allocate_iff_shape.mp alloc) (ih.mp calls)
    · intro h
      cases h with
      | more made tail =>
        exact ⟨_,_,allocate_iff_shape.mpr made,Runs.bind (ih.mpr tail) .done⟩

theorem gathered (h : Gather r fn w shapes items t) :
    w.extendsHeap t ∧ items.map Item.shape = shapes ∧
    ∀ y ∈ items, Stored r fn t y.shape y.id := by
  induction h with
  | nil => exact ⟨World.unchanged _,rfl,fun _ bad => by cases bad⟩
  | more made _ ih =>
    obtain ⟨more,order,all⟩ := ih
    refine ⟨World.append (shape_frame made) more,?_,?_⟩
    · rw [List.map_cons,order]
    · intro y mem
      cases mem with
      | tail _ m => exact all y m
      | head =>
        obtain ⟨_,rfl,rfl⟩ := made
        obtain ⟨_,own,none,_⟩ := World.push_state _ _ _
        exact Stored.preserved ⟨own,none⟩ more

def callback (strict : Bool) (r : Realm) (e : TypeErrorInfo) (c : TemporalDurationReject.Call)
    (i : ObjectId) (f : Fault) (it : Item) : Code S Unit :=
  invoke strict r e c i it.view none f

theorem callback_iff :
    TemporalTables.Implements (S := S) (callback strict r e c i f) (useItem strict r e c i f) :=
  invoke_iff

def objects (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId)
    (c : TemporalDurationReject.Call) (i : ObjectId) (shapes : List Shape) (f : Fault) : Code S Unit :=
  (gather r fn shapes).bind fun items => each r Item.view (callback strict r e c i f) items

theorem objects_iff : Runs sys (objects strict r e fn c i shapes f) w () t ↔
    Run strict r e fn c i w (.objects shapes f) t := by
  rw [objects,Runs.bind_iff,Run]
  exact exists_congr fun _ => exists_congr fun _ => and_congr gather_iff (each_iff callback_iff)

theorem objects_final (h : Gather r fn w shapes items u)
    (run : TemporalInfinity.ForEach r Item.view (useItem strict r e c i f) items u t) :
    w.extendsHeap t ∧ ∀ y ∈ items, Stored r fn t y.shape y.id := by
  obtain ⟨ext,_,all⟩ := gathered h
  have more := each_preserves (fun called => (invoke_frame called).1) run
  exact ⟨World.append ext more,fun y m => (all y m).preserved more⟩

end JsProof.Test262.TemporalDurationRejectComposition
