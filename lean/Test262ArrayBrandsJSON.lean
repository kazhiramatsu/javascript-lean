import Test262ArrayBrandsCall

/-!
Updating length and an ordinary numeric property cannot disturb the
JSON symbol tag. Classify and read the resulting object explicitly.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayBrands
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open ArrayOrder.Read (post)
open IteratorCells.Id (stringProto objectCtor)
open ArrayInherited (lookup)
open ArrayCallback (Event Executes)

variable {m : Method} {h : Memory} {n k : Nat} {x : Datum}

theorem json_frame (ok : setup m (.json n k x) = some h) :
    ∃ o, h.node source = some o ∧
      o.own Tagging.tagKey = some (.data (str "JSON") false false true) := by
  rw [setup] at ok
  obtain ⟨t,first,more⟩ := unpack ok
  have firstRead : t.node source = some (branded.put lengthKey (.fresh (num n))) := by
    have normal : setValue (environment m branded) source lengthKey (num n) =
        some ((environment m branded).setNode source
          (branded.put lengthKey (.fresh (num n)))) := rfl
    rw [normal] at first
    cases first
    rfl
  obtain ⟨_,_,_,_,_,_,eq,before,hit,_,_,_,_,_,other,_⟩ :=
    (OrdinaryIndex.put_iff.mp more).commit.frame
  cases eq
  rw [firstRead] at before
  cases before
  refine ⟨_,hit,?_⟩
  rw [other _ (by intro bad; cases bad)]
  rfl

theorem json_string (ok : setup m (.json n k x) = some h) :
    Tagging.run tagging h (.object source) = some (.normal (str "[object JSON]"),h) := by
  obtain ⟨o,hit,found⟩ := json_frame ok
  have lookup : Get IteratorCells.invoke h source Tagging.tagKey (.object source)
      h.nodes.length (.normal (str "JSON"),h) :=
    ⟨_,(Search.own (n:=0) hit found).mono
      (Nat.lt_of_le_of_lt (Nat.zero_le source) (Heap.node_lt hit)),.data⟩
  have order : Tagging.Ordered tagging h (.object source) := by
    intro _ _ _ _ _ _ _ _ _ falseProxy
    cases falseProxy
  have classified : Arrays.Classifies tagging.brands h (.object source) (.normal false) :=
    .ordinary hit rfl rfl
  have observation := Tagging.Describes.read (ops:=tagging) (h:=h)
    (v:=.object source) (i:=source) (t:=h) (observed:=(.normal (str "JSON"),h))
    rfl classified (get_iff.mp lookup)
  exact Tagging.complete order observation
end JsProof.Test262.ArrayBrands
