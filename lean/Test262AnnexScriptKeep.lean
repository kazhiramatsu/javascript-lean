import Test262AnnexBarrierCells
import Test262AnnexEval

/-!
An ordinary declaration allocates its prototype and the function in distinct fresh cells. Earlier references survive any later sequence of declarations, assignments, comparisons and snapshots, even across a second publication under the same name.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexScript
open GeneratorMeta (key ascii num str unpack repack)
open AnnexEval (V State Home Name Form Literal Block Slot Command Code Outcome Probe Source
  enter allocate get invoke Step Trace Instantiated Installed claims)
open ScopeEval (allowed)
open AnnexProperty (permit)

/-- An allocated ordinary function stays reachable from a saved reference,
even if the lexical name is subsequently assigned a different value. -/
def Saved (s : State) (i : Nat) (r : V) :=
  i < s.functions.heap.nodes.length ∧ invoke s (.object i) = some r

theorem Saved.frame (ok : Saved s i r) (unchanged : t.functions = s.functions)
    (table : t.returns = s.returns) : Saved t i r := by
  rw [Saved,unchanged,invoke,unchanged,table]
  exact ok

theorem alloc_index (s : State) (b : Literal) :
    (allocate s b).1 = s.functions.heap.nodes.length+1 := by
  dsimp only [allocate,GeneratorMeta.World.ordinary,GeneratorMeta.World.fresh,Objects.Heap.allocate]
  rw [List.length_append]; rfl

theorem alloc_size (s : State) (b : Literal) :
    (allocate s b).2.functions.heap.nodes.length = s.functions.heap.nodes.length+2 := by
  dsimp only [allocate,GeneratorMeta.World.ordinary,GeneratorMeta.World.fresh,Objects.Heap.allocate]
  rw [List.length_append,List.length_append]; rfl

theorem allocated (s : State) (b : Literal) :
    Saved (allocate s b).2 (allocate s b).1 b.value := by
  exact ⟨by rw [alloc_index,alloc_size];exact Nat.lt_succ_self _,AnnexEval.newly_callable ..⟩

theorem Saved.older (was : Saved s i r) (b : Literal) : i < (allocate s b).1 := by
  rw [alloc_index]
  exact Nat.lt_succ_of_lt was.1

theorem Saved.alloc (was : Saved s i r) (b : Literal) : Saved (allocate s b).2 i r := by
  have different := Nat.ne_of_lt (was.older b)
  have old := Nat.ne_of_lt was.1
  refine ⟨by rw [alloc_size];exact Nat.lt_succ_of_lt (Nat.lt_succ_of_lt was.1),?_⟩
  let id := (allocate s b).1
  change (do
    let .ordinary := GeneratorMeta.slot i
      ((id,.ordinary)::(s.functions.heap.nodes.length,.plain)::s.functions.slots) | none
    pure (← AnnexEval.lookup i ((id,b)::s.returns)).value) = some r
  have role : GeneratorMeta.slot i
      ((id,.ordinary)::(s.functions.heap.nodes.length,.plain)::s.functions.slots) =
      s.functions.role i := by
    rw [GeneratorMeta.slot,ite_eq_right different,GeneratorMeta.slot,ite_eq_right old]
    rfl
  have entry : AnnexEval.lookup i ((id,b)::s.returns) = AnnexEval.lookup i s.returns := by
    rw [AnnexEval.lookup,ite_eq_right different]
  rw [role,entry]
  exact was.2

theorem installed (h : Installed home b s t) : Saved t (allocate s b).1 b.value :=
  let frames := AnnexEval.write_frames h.frame
  (allocated s b).frame frames.1 frames.2.1

theorem Saved.step (was : Saved s i r) (h : Step home s c out) : Saved out.2 i r := by
  cases h with
  | declaration => exact was
  | check => exact was
  | assign change =>
    obtain ⟨fn,table,_⟩ := AnnexEval.write_frames change
    exact was.frame fn table
  | block _ copy =>
    obtain ⟨fn,table,_⟩ := AnnexEval.write_frames copy.frame
    exact (was.alloc _).frame fn table
  | capture write =>
    obtain ⟨_,_,_,_,fn,table⟩ := AnnexEval.saved write
    exact was.frame fn table

theorem Saved.trace (was : Saved s i r) (steps : Trace home body prior s out) : Saved out.2 i r := by
  induction steps with
  | nil => exact was
  | cons h _ ih => exact ih (was.step h)

theorem installed_persists (made : Installed home b s t) (later : Trace h xs prior t out) :
    Saved out.2 (allocate s b).1 b.value :=
  (installed made).trace later

theorem distinct_calls (made : Installed home b s t) (later : Trace h xs prior t out)
    (newer : Installed home' c out.2 u) :
    (allocate s b).1 < (allocate out.2 c).1 ∧
    invoke u (.object (allocate s b).1) = some b.value ∧
    invoke u (.object (allocate out.2 c).1) = some c.value := by
  have kept := installed_persists made later
  obtain ⟨fn,table,_⟩ := AnnexEval.write_frames newer.frame
  exact ⟨kept.older _,((kept.alloc c).frame fn table).2,newer.call⟩

end JsProof.Test262.AnnexScript
