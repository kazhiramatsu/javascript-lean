import Test262IteratorScopeSeries

/-!
The for-of variant uses an immutable array literal. Its iterator
projection has no references to the observed unscopables object, so
the property operations on that separate projection cannot change
the traversal. The exhausted result is required after the three values.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorScope
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (Probe Helpers World ascii)
open KeyedTable.Read (Reader take text word datum)
open IteratorPlan (staticRead static_get)
open IteratorProps.Read (flags boolean)
open IteratorFrom.Read (close)
open IteratorStream.Read (checkStart)
open Assign (lengthKey)
open Iteration
open IteratorMembers (start scope listId scopeKey protoId)

def textValue (s : Text) : V := .primitive (.text s)
def items (a b c : Text) := [textValue a,textValue b,textValue c]
def layout : Indexed.Layout := ⟨0,1⟩
def ops : Indexed.Ops Unit := Indexed.plain layout

def literal (a b c : Text) : Object :=
  Arrays.build (some layout.array) 3 ((items a b c).map some)

def source (a b c : Text) : Indexed.World Unit :=
  Indexed.start ⟨[{},Arrays.build (some 0) 0 [],literal a b c],()⟩ 2 .value

def Finished (a b c : Text) : Prop :=
  Arrays.literal (some layout.array) ((items a b c).map some) = some (literal a b c) ∧
    ∃ t, Indexed.Collected ops (source a b c) (items a b c) t ∧ t.cursor.source = none

theorem picked {w : Indexed.World Unit} (a b c : Text) (i n : Nat) (v : V)
    (present : w.heap.node 2 = some (literal a b c)) (height : w.heap.nodes.length = n+1)
    (within : i < 3) (item : Arrays.slot ((items a b c).map some) i = some v) :
    ops.element w 2 i = some (v,w) := by
  have own := Arrays.build_slot (xs:=(items a b c).map some) (some layout.array) 3
    (show 3 ≤ Arrays.maxLength from by decide)
    (Nat.lt_trans within (show 3 < Arrays.maxLength from by decide))
  rw [item] at own
  have path : Search w.heap 2 (Assign.indexKey i) (n+1) (some ⟨2,.fresh v⟩) :=
    .own present own
  have seen : Indexed.read w.heap 2 (Assign.indexKey i) = some v := by
    rw [Indexed.read,height,search_iff.mp path]
    rfl
  change (Indexed.read w.heap 2 (Assign.indexKey i)).map _ = _
  rw [seen]
  rfl

set_option exponentiation.threshold 4096 in
theorem finished (a b c : Text) : Finished a b c := by
  let w := source a b c
  let x := (Indexed.emit layout (Indexed.advance w 0) (textValue a) false).2
  let y := (Indexed.emit layout (Indexed.advance x 1) (textValue b) false).2
  let z := (Indexed.emit layout (Indexed.advance y 2) (textValue c) false).2
  refine ⟨rfl,(Indexed.finish layout (Indexed.stopped z)).2,?_,rfl⟩
  refine .more (j:=3) (t:=x) ?_ rfl rfl ?_
  · refine .emit (a:=2) (len:=3) (u:=w) (t:=Indexed.advance w 0) (v:=textValue a)
      rfl rfl (by decide) (show 0 < 3 from by decide) (.value ?_)
    exact picked a b c 0 2 (textValue a) rfl rfl (by decide) rfl
  refine .more (j:=4) (t:=y) ?_ rfl rfl ?_
  · refine .emit (a:=2) (len:=3) (u:=x) (t:=Indexed.advance x 1) (v:=textValue b)
      rfl rfl (by decide) (show 1 < 3 from by decide) (.value ?_)
    exact picked a b c 1 3 (textValue b) rfl rfl (by decide) rfl
  refine .more (j:=5) (t:=z) ?_ rfl rfl ?_
  · refine .emit (a:=2) (len:=3) (u:=y) (t:=Indexed.advance y 2) (v:=textValue c)
      rfl rfl (by decide) (show 2 < 3 from by decide) (.value ?_)
    exact picked a b c 2 4 (textValue c) rfl rfl (by decide) rfl
  refine .stop (j:=6) (Indexed.step_iff.mp ?_) ?_
  · rfl
  · rfl

def Program.checks : Program → List Check
  | .listed _ checks => checks
  | .loop a b c e _ => [⟨a,e⟩,⟨b,e⟩,⟨c,e⟩]

def Program.iterated : Program → Prop
  | .listed .. => True
  | .loop a b c .. => Finished a b c

theorem Program.exhaustive (p : Program) : p.iterated := by
  cases p with
  | listed => exact True.intro
  | loop => exact finished _ _ _
end JsProof.Test262.IteratorScope
