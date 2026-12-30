import Test262TemporalOverflowReadCalls

/-!
The early failure still allocates the supplied proxy or the literal with an enumerable accessor. Neither object can be observed by the failed conversion. The final comparison uses a fresh empty literal.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOverflowRead
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Observed
open Objects.Temporal.Options (Field ascii)
open TemporalInvalid (Realm Site Ready Live)
open TemporalDefault (Expect)
open TemporalLex (take Reader word string family arrow)
open TemporalTypes (TypeErrorInfo Global Fault Caught Clean Stored)
variable {S : Type} {w u t : World S} {r : Realm} {e : TypeErrorInfo} {i d a : ObjectId}
variable {f : Family} {s : Text} {b : Bag} {p : Program} {x : Series} {v : ISO.Reading}
variable {keys : List Field} {events : List Event} {opt : Setup}
open TemporalObserved (Handles Installed install)
variable {strict : Bool} {j k : ObjectId} {q : World S}

def accessor (r : Realm) (g : ObjectId) :=
  let obj : Object := {prototype := some r.objectProto}
  obj.put (TemporalOptions.fieldKey .overflow) (.accessor (some g) none true true)

inductive Built (r : Realm) (w : World S) : Setup → ObjectId → World S → Prop where
  | proxy {b : Bag} {d i : ObjectId} {t : World S} :
      d = w.heap.nodes.length → i = d+1 →
      t = (w.push (TemporalObserved.table b) none).push {} none →
      t.heap.node d = some (TemporalObserved.table b) → t.heap.node i = some {} →
      Built r w (.wrapped b) i t
  | literal {s : Text} {g i : ObjectId} {t : World S} :
      g = w.heap.nodes.length → i = g+1 →
      t = (w.push {} none).push (accessor r g) none →
      t.heap.node i = some (accessor r g) →
      (accessor r g).own (TemporalOptions.fieldKey .overflow) =
        some (.accessor (some g) none true true) →
      Built r w (.getter s) i t

theorem built (r : Realm) (w : World S) (opt : Setup) :
    ∃ i t, Built r w opt i t ∧ w.extendsHeap t := by
  cases opt with
  | wrapped bag =>
    let d := TemporalObserved.table bag
    obtain ⟨_,node,_,wu⟩ := World.push_state w d none
    obtain ⟨_,proxy,_,ut⟩ := World.push_state (w.push d none) {} none
    exact ⟨_,_,.proxy rfl (by simp [World.push,Heap.allocate]) rfl (ut.2 _ _ node).1 proxy,World.append wu ut⟩
  | getter value =>
    obtain ⟨_,_,_,wu⟩ := World.push_state w {} none
    obtain ⟨_,node,_,ut⟩ := World.push_state (w.push {} none) (accessor r w.heap.nodes.length) none
    exact ⟨_,_,.literal rfl (by simp [World.push,Heap.allocate]) rfl node (Object.own_put _ _ _),World.append wu ut⟩

def Empty (r : Realm) (w t : World S) : Prop :=
  ∃ a, TemporalTypes.Literal r w [] a t ∧ TemporalTypes.Available t a 0 0 [] ∧
    TemporalObserved.agrees [] [] = true ∧ w.extendsHeap t

theorem empty (r : Realm) (w : World S) : ∃ t, Empty r w t ∧ w.extendsHeap t := by
  obtain ⟨a,t,ordered,available,ex⟩ := TemporalTypes.literal r w (vs := []) (by decide)
  exact ⟨_,⟨a,ordered,available,rfl,ex⟩,ex⟩

def Early (strict : Bool) (r : Realm) (e : TypeErrorInfo) (w t : World S)
    (opt : Setup) (f : Family) (s : Text) :=
  ∃ i u v, Built r w opt i u ∧ Lookup strict r f u ∧ Failed f s ∧
    (∀ k, invoke f (.string s) k = some (.error .range,[])) ∧
    Caught r e u v .range ∧ Empty r v t ∧ w.extendsHeap t

theorem early (strict : Bool) (opt : Setup) (ctx : Context r e f w)
    (bad : failed f s = true) : ∃ t, Early strict r e w t opt f s := by
  obtain ⟨i,u,setup,wu⟩ := built r w opt
  have live := (ctx.keep wu).global
  obtain ⟨v,err,uv⟩ := TemporalTypes.caught live .range
  obtain ⟨t,check,vt⟩ := empty r v
  have problem := failed_sound bad
  exact ⟨_,i,u,v,setup,live.site.resolved strict,problem,problem.before_reads,
    err,check,World.append wu (World.append uv vt)⟩

end JsProof.Test262.TemporalOverflowRead
