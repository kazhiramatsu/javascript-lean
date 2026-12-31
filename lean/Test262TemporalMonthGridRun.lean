import Test262TemporalMonthGridStep

/-!
Read the outer array through its final length check. Preserve every earlier row across the heap extensions performed by later elements and loop bodies.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthGrid
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalAccessor (Site Realm Source Live Converted Obtained)
open TemporalWeekGrid (Home Extra Receiver)
open TemporalLex (Reader take word)
open GeneratorMeta (key V ascii)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Available)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalWeekGrid (Origin project projected)
open Projection (Scalar)
variable {S : Type} {w u t z : World S} {i j d k : ObjectId} {s : Site} {r : Realm}
  {e : Extra} {a : Row} {v y : Payload} {strict : Bool} {p : Program}

inductive Loop (strict : Bool) (r : Realm) (e : Extra) (s : Site) (i n : Nat) :
    World S → Nat → List Cell → World S → Prop where
  | done {w : World S} : Reads w.heap i lengthKey (number n) → Loop strict r e s i n w n [] w
  | more {w u t : World S} {pos cs} {c : Cell} :
      Reads w.heap i lengthKey (number n) → pos < n →
      Reads w.heap i (indexKey pos) c.ref → Step strict r e s c w u →
      Loop strict r e s i n u (pos+1) cs t → Loop strict r e s i n w pos (c::cs) t

theorem loop (strict : Bool) {cs : List Cell} {n pos : Nat} (home : Home r e s w)
    (ready : ∀ c ∈ cs, Ready r s w c) (items : Available w i n pos (cs.map Cell.ref)) :
    ∃ z, Loop strict r e s i n w pos cs z ∧ w.extendsHeap z := by
  induction cs generalizing w pos with
  | nil =>
    have eq : pos = n := items.1
    rw [eq]
    exact ⟨_,.done (items.2 _ (World.unchanged _)).1,World.unchanged _⟩
  | cons c cs ih =>
    rw [List.map_cons] at items
    obtain ⟨len,get⟩ := items.2 _ (World.unchanged _)
    obtain ⟨u,run,ext⟩ := step strict home (ready c (.head _))
    obtain ⟨z,rest,more⟩ := ih (home.keep ext)
      (fun b m => (ready b (.tail c m)).keep ext) (items.next ext)
    have lt : pos < n := by
      have eq : pos + ((cs.map Cell.ref).length+1) = n := items.1
      rw [← eq,Nat.add_succ]
      exact Nat.succ_le_succ (Nat.le_add_right _ _)
    exact ⟨z,.more len lt (get 0 c.ref rfl) run rest,World.append ext more⟩

structure Runs (strict : Bool) (r : Realm) (e : Extra) (d : ObjectId) (p : Program)
    (w z : World S) : Prop where
  result : ∃ u t cs i, Built strict r d w p.rows u cs ∧
    TemporalTypes.Literal (arrayRealm d) u (cs.map Cell.ref) i t ∧
    Bound strict "tests" (.object i) ∧ Loop strict r e p.site i p.rows.length t 0 cs z
  ext : w.extendsHeap z

theorem runs (strict : Bool) (d : ObjectId) (home : Home r e p.site w)
    (small : p.rows.length ≤ Arrays.maxLength) (ok : p.rows.all (correct p.site) = true) :
    ∃ z, Runs strict r e d p w z := by
  obtain ⟨u,cs,built,wu,len,ready⟩ := build strict d home ok
  have size : (cs.map Cell.ref).length = p.rows.length := (List.length_map Cell.ref).trans len
  obtain ⟨i,t,lit,items,ut⟩ := TemporalTypes.literal (arrayRealm d) u (vs := cs.map Cell.ref)
    (size.symm ▸ small)
  have wt := World.append wu ut
  rw [size] at items
  obtain ⟨z,done,tz⟩ := loop strict (home.keep wt) (cs := cs)
    (fun c h => (ready c h).keep ut) items
  exact ⟨z,⟨u,t,cs,i,built,lit,bound _ _ _,done⟩,World.append wt tz⟩

end JsProof.Test262.TemporalMonthGrid
