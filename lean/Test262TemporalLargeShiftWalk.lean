import Test262TemporalLargeShiftInvoke

/-!
Destructure the pair returned by each array step. Bind the label and
record by value, then invoke the method on the same saved receiver.
The next iteration starts in the heap left by the previous catch.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLargeShift
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalLex (take Reader word string arrow)
open TemporalInvalid (Realm Live Site Ready Caught)
open TemporalTypes (Bag Stored Available Clean duration validDuration negateDuration)
open TemporalStringPrecision (Bound bound Saved)
open GeneratorMeta (key ascii V)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
variable {S : Type} {r : Realm} {i j k m n off a : ObjectId} {w t z h u : World S}
variable {strict sub : Bool} {row : Row} {ns rows : List Row} {p : Program}
variable {vs : List V} {val : V} {v : Payload}
open TemporalShiftError (site)
open Constrain (Form observe overflow)

def Unpack (strict : Bool) (r : Realm) (w : World S) (val : V) (row : Row) (j : ObjectId) :=
  ∃ b, val = .object b ∧ Reads w.heap b lengthKey (.primitive (.number (.ofNat 2))) ∧
    Reads w.heap b (indexKey 0) (.object j) ∧ Bound strict "arg" (.object j) ∧
    Reads w.heap b (indexKey 1) (TemporalInvalid.text row.label) ∧
    Bound strict "descr" (TemporalInvalid.text row.label) ∧ Stored r row.fields j w

theorem unpack (strict : Bool) (h : Visible r w row val) :
    ∃ j, Unpack strict r w val row j ∧ Stored r row.fields j w := by
  obtain ⟨j,b,same,record,ready⟩ := h
  obtain ⟨len,read⟩ := ready.2 _ (World.unchanged _)
  exact ⟨j,⟨b,same,len,read 0 _ rfl,bound _ _ _,read 1 _ rfl,bound _ _ _,record⟩,record⟩

inductive Walk (strict : Bool) (r : Realm) (sub : Bool) (v : Payload) (i a n : ObjectId) :
    World S → Nat → List Row → World S → Prop where
  | done {w : World S} : Reads w.heap a lengthKey (.primitive (.number (.ofNat n))) →
      Walk strict r sub v i a n w n [] w
  | next {w u t z : World S} {k j : Nat} {row : Row} {rows : List Row} {val : V} :
      Reads w.heap a lengthKey (.primitive (.number (.ofNat n))) → k < n →
      Reads w.heap a (indexKey k) val → Unpack strict r w val row j →
      Invocation r sub v i j row w u t →
      Walk strict r sub v i a n t (k+1) rows z → Walk strict r sub v i a n w k (row::rows) z

theorem walk (strict : Bool) (ctx : Context r sub v i w) (staged : Staged r w rows vs)
    (data : Available w a n off vs) (ok : rows.all (Row.ok v sub) = true) :
    ∃ t, Walk strict r sub v i a n w off rows t ∧ w.extendsHeap t := by
  induction rows generalizing vs w off with
  | nil =>
    cases staged
    have same : off = n := data.1
    rw [same]
    exact ⟨_,.done (data.2 _ (World.unchanged _)).1,World.unchanged _⟩
  | cons row rows ih =>
    cases staged with
    | @next _ val _ vs head rest =>
      obtain ⟨len,read⟩ := data.2 _ (World.unchanged _)
      have lt : off < n := by
        have size : off + (vs.length + 1) = n := data.1
        rw [← size,Nat.add_succ]
        exact Nat.succ_le_succ (Nat.le_add_right _ _)
      rw [List.all_cons,Bool.and_eq_true] at ok
      obtain ⟨j,binding,record⟩ := unpack strict head
      obtain ⟨u,t,call⟩ := invoke ctx record ok.1
      have ext := call.extension
      obtain ⟨z,tail,later⟩ := ih (ctx.keep ext) (rest.keep ext) (data.next ext) ok.2
      exact ⟨z,.next len lt (read 0 _ rfl) binding call tail,World.append ext later⟩

end JsProof.Test262.TemporalLargeShift
