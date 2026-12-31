import Test262SmTypedWalkInput

/-!
Recover every returned value and done flag from the actual iterator-result objects. The pair case includes both fresh array indices and its length. The open view is renamed only in the independent iterator store, keeping all original element bytes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedWalk
open Objects
open Values (Number Datum Text)
open GeneratorMeta (flag key num V unpack repack guarded fn hidden ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open TypedArrayStates (target targetId bufferId)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot)
open FunctionNew (Store deny)
open ByteConversions (Column atIndex)
open SmTypedSeries (cell)
open SmTypedDense (blank)
open SmTypedSet (config live)
open SmTypedShell (Ctor roster)
open SmTypedClone (numeric Each each_iff Accepted Holds record)
open SmTypedAcross (source Fits)
open DataViews (Bytes)
open Objects.Iteration
open TypedArrays.Iter (rows Row Trace)
open Indexed (Kind)

open TypedIterCore (projected bytes access Next start)
open IteratorIndexed (initial layout)
open TypedArrays.Iter (Delivered Extends)
open IteratorResult (doneKey valueKey)

def valueOf (h : Heap S) (shape : Indexed.Layout) (v : V) : Option Row → Prop
  | none => v = .undef
  | some (.single d) => v = .primitive d
  | some (.pair i d) =>
    ∃ j, v = .object j ∧ h.node j = some (Indexed.pair shape i (.primitive d)) ∧
      ∀ fn : Calls S,
        Get fn h j (Assign.indexKey 0) v 1 (.normal (num i),h) ∧
        Get fn h j (Assign.indexKey 1) v 1 (.normal (.primitive d),h) ∧
        Get fn h j Assign.lengthKey v 1 (.normal (num 2),h)

def Inspected (p : Indexed.Layout) (out : Indexed.Answer S) (row : Option Row) :=
  let h := out.2.heap
  ∃ v, valueOf h p v row ∧ ∀ fn : Calls S,
    Get fn h out.1 valueKey (.object out.1) 1 (.normal v,h) ∧
    Get fn h out.1 doneKey (.object out.1) 1 (.normal (flag row.isNone),h)

theorem inspected (delivered : Delivered p h r out) : Inspected p out (some r) := by
  cases delivered with
  | single made => exact ⟨_,rfl,fun _ => made.reads _⟩
  | @pair j _ i d _ _ here made =>
    refine ⟨_,?_,fun _ => made.reads _⟩
    refine ⟨j,rfl,here,?_⟩
    intro call
    have props := (Indexed.pair_fields p i (.primitive d)).2
    exact ⟨⟨_,.own here props.1,.data⟩,
      ⟨_,.own here props.2.1,.data⟩,⟨_,.own here props.2.2,.data⟩⟩

inductive Seen (f : Heap S → Prop) (p : Indexed.Layout) (a : Witness) (cells : Indexed.Cells) :
    Indexed.World S → List Row → Indexed.World S → Prop
  | finish (read : f u.heap) (call : Indexed.viewNext p a cells u = some (.normal out))
      (checked : Inspected p out none) (closed : out.2.cursor.source = none) :
      Seen f p a cells u [] out.2
  | next (read : f u.heap) (call : Indexed.viewNext p a cells u = some (.normal out))
      (checked : Inspected p out (some r)) (tail : Seen f p a cells out.2 rs t) :
      Seen f p a cells u (r::rs) t

theorem allObserved (exec : Trace f p a cells u rs t) :
    Seen f p a cells u rs t ∧ Extends u.heap t.heap ∧ t.cursor.source = none := by
  induction exec with
  | done read call made closed =>
    exact ⟨.finish read call ⟨_,rfl,fun _ => made.reads _⟩ closed,made.2.2.1,closed⟩
  | more read call result _ ih =>
    exact ⟨.next read call (inspected result) ih.1,fun i o old =>
      ih.2.1 _ _ (result.preserved i o old),ih.2.2⟩

def AllSteps (s : Snapshot) (k : Indexed.Kind) (xs : Column) :=
  let it := start initial k
  let w := projected s k
  TypedRange.Indexed w s.little s.bytes xs ∧
  IteratorObjects.accepts it.id (.object it.id) = true ∧
  ∃ t, Trace (Next it.id) layout w (TypedIterCore.bytes s) it.active (rows k 0 xs) t ∧
    Seen (Next it.id) layout w (TypedIterCore.bytes s) it.active (rows k 0 xs) t ∧
    t.cursor.source = none ∧ Extends it.active.heap t.heap

theorem allSteps (k : Indexed.Kind) (h : Holds a le bs 0 xs)
    (size : a.length = some xs.length) (small : xs.length ≤ 10) :
    AllSteps ⟨a,le,bs⟩ k xs := by
  let s : Snapshot := ⟨a,le,bs⟩
  let it := start initial k
  have memory : ∀ i d, atIndex xs i = some d → s.value i = .primitive d := by
    intro i d atI
    have read := h i d atI
    rw [Nat.zero_add] at read
    exact read
  have len : (projected s k).length = some xs.length := size
  have sourceCells : TypedArrays.Iter.Matches (TypedIterCore.bytes s) 0 xs := TypedIterCore.cells
    (fun i d hit => by rw [Nat.zero_add]; exact memory _ _ hit)
  have bound : 0 + xs.length ≤ ArraySearch.limit := by
    rw [Nat.zero_add]
    exact Nat.le_trans small (by decide)
  have limit : (projected s k).length = some (0 + xs.length) := by
    rw [Nat.zero_add]; exact len
  obtain ⟨t,run⟩ := TypedArrays.Iter.traversed (w:=it.active) (p:=layout)
    xs (access k) rfl limit bound sourceCells
  obtain ⟨seen,unchanged,closed⟩ := allObserved run
  exact ⟨TypedRange.indexed len small memory,IteratorObjects.accepts_iff.mpr rfl,
    t,run,seen,closed,unchanged⟩

structure Walk (c : Ctor) (k : Indexed.Kind) (o : Input) : Prop where
  creates : Created c o
  opens : TypedRange.Lookup (TypedIterCore.method k).key (TypedIterCore.method k)
    (config c.element o.size) (live c.element o.size)
  validated : TypedArrays.validate
    ((config c.element o.size).store (live c.element o.size)).slots
    ((config c.element o.size).store (live c.element o.size)).load target =
      .normal (SmTypedSeries.view c.element o.size)
  starts : ∀ le, ∃ h t, Backed c o le h t
  reads : ∀ le h t, Backed c o le h t →
    AllSteps ⟨source c o.values,le,t⟩ k o.values

theorem walked (k : Indexed.Kind) (mem : c ∈ roster .any) (ok : Checked o) :
    Walk c k o := by
  have made := created mem ok
  have bound := Nat.le_trans ok.size (show 10 ≤ 4096 by decide)
  refine ⟨made,TypedIterCore.lookup _ _ _,(SmTypedSet.built _ bound).made.validated,
    made.backed,?_⟩
  intro le h t backed
  exact allSteps _ backed.stored made.returned.size (o.length.symm ▸ ok.size)

end JsProof.Test262.SmTypedWalk
