import Test262IteratorResizeView

/-!
Relate the normalized observation of one key, value or pair to the
actual iterator result object. Converting a BigInt passes through
Number(value) only in the observing code. A key never reads a cell.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Fixed SetRead Witness View)
open DataViews (Bytes zeros)
open Resizable (Block)
open ForOf.Resize (scalar conversion observed load)
open TypedArrayResize (format)


inductive Row where
  | item (x : Nat)
  | pair (i x : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

def row (j x : Nat) : Kind → Row
  | .key => .item j
  | .value => .item x
  | .entry => .pair j x

inductive Pull where
  | typeError | done
  | yield (value : Row)

def pull (s : Buffer) (r : Region) (j : Nat) (k : Kind) : Pull :=
  match r.length s.size with
  | none => .typeError
  | some n => if j < n then .yield (row j (s.cell (r.offset+j)) k) else .done

def fetch (r : Region) (e : Element) (le : Bool) (b : Block) : Indexed.Cells :=
  fun i => some (load e le (r.offset+i) b)

abbrev HeapState := StringScripts.World
abbrev Level := IteratorIndexed.Level
abbrev Answer := Indexed.Answer StringScripts.State
abbrev layout := IteratorIndexed.layout

def here (h : HeapState) (k : Kind) (i : Nat) : Level := ⟨h,⟨some owner,k,i⟩⟩

inductive Decoded (h : HeapState) : Objects.Value → Row → Prop where
  | scalar : ForOf.Resize.observed v = some (.ofNat n) → Decoded h v (.item n)
  | array : h.node pairId = some (Indexed.pair layout i v) →
      ForOf.Resize.observed v = some (.ofNat n) → Decoded h (.object pairId) (.pair i n)

theorem Decoded.cells {h id i n} (read : Decoded h (.object id) (.pair i n)) :
    ∃ o v, h.node id = some o ∧
      o.own (Assign.indexKey 0) = some (.fresh (Indexed.number i)) ∧
      o.own (Assign.indexKey 1) = some (.fresh v) ∧
      o.own Assign.lengthKey = some (Arrays.lengthDesc 2 true) ∧
      ForOf.Resize.observed v = some (.ofNat n) := by
  cases read with
  | array hit obs => exact ⟨_,_,hit,rfl,rfl,rfl,obs⟩

def request (r : Region) (e : Element) (le : Bool) (b : Block) (w : Level) :=
  Indexed.viewNext layout (r.record e b) (fetch r e le b) w

structure Produced (r : Region) (e : Element) (le : Bool) (b : Block) (w : Level)
    (x : Row) (out : Answer) : Prop where
  step : request r e le b w = some (.normal out)
  position : out.2 = here out.2.heap w.cursor.kind (w.cursor.index+1)
  fields : ∃ h v, IteratorResult.Created h layout.object v false out.1 out.2.heap ∧
    Decoded out.2.heap v x

variable {r : Region} {e : Element} {le : Bool} {s : Buffer} {b : Block}
  {j n : Nat} {k : Kind} {x : Row}

theorem rejected (image : Image e le s b) (bad : pull s r j k = .typeError)
    (h : HeapState) : request r e le b (here h k j) = some .typeError := by
  refine Indexed.view_error.mpr ⟨rfl,?_⟩
  cases invalid : (r.record e b).outOfBounds with
  | true => rfl
  | false =>
    rw [pull,Region.length,ite_eq_left ((bounds image).mp invalid)] at bad
    dsimp only at bad
    split at bad <;> cases bad

theorem exhausted (image : Image e le s b) (done : pull s r j k = .done)
    (h : HeapState) : request r e le b (here h k j) =
      some (.normal (Indexed.finish layout (Indexed.stopped (here h k j)))) := by
  cases size : r.length s.size with
  | none => rw [pull,size] at done; cases done
  | some n =>
    rw [pull,size] at done
    dsimp only at done
    split at done
    · cases done
    next over =>
      have len := (measured image).trans size
      exact (Indexed.view_normal rfl (Indexed.view_valid len)).mpr
        (.exhausted rfl (Indexed.view_measured len) (limit image size) (Nat.le_of_not_lt over))

theorem yielded (image : Image e le s b) (item : pull s r j k = .yield x)
    (h : HeapState) : ∃ out, Produced r e le b (here h k j) x out := by
  cases size : r.length s.size with
  | none => rw [pull,size] at item; cases item
  | some n =>
    rw [pull,size] at item
    dsimp only at item
    split at item
    next lt =>
      cases item
      have len := (measured image).trans size
      have cell := image.atIndex _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left lt _) (room size))
      have obs := (congrArg ForOf.Resize.observed cell).trans (ForOf.Resize.number_of_scalar _ _)
      let ops : Indexed.Ops StringScripts.State := Indexed.fromView layout (r.record e b) (fetch r e le b)
      let w := fun l => Indexed.advance (here h l j) j
      let v := load e le (r.offset+j) b
      have read : ∀ l, ops.element (w l) owner j = some (v,w l) := fun _ => rfl
      have bound := limit image size
      cases k with
      | key =>
        refine ⟨_,(Indexed.view_normal rfl (Indexed.view_valid len)).mpr
          (.emit rfl (Indexed.view_measured len) bound lt .key),rfl,?_⟩
        exact ⟨_,_,IteratorResult.created _ _ _ _,.scalar rfl⟩
      | value =>
        refine ⟨_,(Indexed.view_normal rfl (Indexed.view_valid len)).mpr
          (.emit rfl (Indexed.view_measured len) bound lt (.value (read .value))),rfl,?_⟩
        exact ⟨_,_,IteratorResult.created _ _ _ _,.scalar obs⟩
      | entry =>
        refine ⟨_,(Indexed.view_normal rfl (Indexed.view_valid len)).mpr
          (.emit rfl (Indexed.view_measured len) bound lt (.entry (read .entry))),rfl,?_⟩
        let pack := Indexed.pack layout j v (w .entry)
        have created := (Indexed.emitted layout pack.2 pack.1 false).2
        have existsPair := h.node_allocate (Indexed.pair layout j v)
        exact ⟨_,_,created,.array (created.2.2.1 _ _ existsPair) obs⟩
    · cases item
end JsProof.Test262.IteratorResize
