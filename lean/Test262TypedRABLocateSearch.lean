import Test262TypedRABLocateSyntax
import ObjectTypedSearchRun

/-!
ECMA-262 (2025) §§23.2.3.16, 17 and 20. Read the current internal
length before converting the fromIndex. The source language admits only
Number literals and an absent fromIndex, so conversion cannot change the
backing store. Each probe is justified by an actual indexed access.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABLocate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region Name owner extent)
open IteratorRegrow (Views)
open IteratorResizeCallback (State Memory initial emitted atIndex concrete projected)
open IteratorStable (Setup Action Engine)
open IteratorLocate (Raw Call Line)
open ArraySearch (Method)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat width site name)
open TypedArrays.Search (Input Backing Faithful Invoked SnapshotOf)
open IteratorLocate (ops Access slot)

def input (r : Region) (s : Buffer) (big : Bool) (m : Method)
    (needle : Option Nat) (start : Option Number) : Input Unit :=
  ⟨m,(needle.map (emitted big)).getD .undef,fun _ => r.length s.size,
   fun _ => (.normal (start.map ArraySearch.truncate),()),
   fun _ => atIndex big r s⟩

def backing (r : Region) (s : Buffer) (big : Bool) : Backing Unit State :=
  ⟨fun _ => ops r s big,fun _ => initial,owner⟩

def expect (raises : Bool) (value : α) : Objects.Completion α :=
  if raises then .typeError else .normal value

def search (r : Region) (s : Buffer) (big : Bool) (m : Method)
    (needle : Option Nat) (start : Option Number) (answer : Datum) (raises : Bool) :=
  decide ((TypedArrays.Search.run (input r s big m needle start) ()).1 =
          expect raises (.primitive answer))

variable {r : Region} {s : Buffer} {e : Element} {le : Bool} {b : Block}
  {m : Method} {v : Option Nat} {off : Option Number} {raises : Bool} {d : Datum}

theorem matching (m : Method) (read : TypedArrays.Search.Read) (k : Nat) :
    slot m (read k) = TypedArrays.Search.observe m read k := by
  rw [slot,TypedArrays.Search.observe]
  cases m <;> cases read k <;> rfl

theorem faithful (image : Image e le s b) (access : Access r s e le b)
    (m : Method) (needle : Option Nat) (start : Option Number) :
    Faithful (backing r s (format e).big) (input r s (format e).big m needle start) () := by
  intro n off t size _ j hit
  change r.length s.size = some (n+1) at size
  let w := ArraySearch.window m (n+1) off
  change j < w.count at hit
  have inside : w.index j < n+1 := by
    have bound := ArraySearch.Window.within hit
    rw [show w.length = n+1 from ArraySearch.window_length ..] at bound
    exact bound
  have small : n+1 ≤ Arrays.maxLength :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (IteratorResize.room size))
      (Nat.le_trans image.bound (by decide))
  have exact := access.search initial m _ (Nat.lt_of_lt_of_le inside small)
  rw [projected image,matching] at exact
  exact exact

def Searched (r : Region) (s : Buffer) (big : Bool) (m : Method)
    (needle : Option Nat) (start : Option Number) (answer : Datum) (raises : Bool) :=
  Invoked (backing r s big) (input r s big m needle start) ()
    (expect raises (.primitive answer),())

theorem searched (image : Image e le s b) (access : Access r s e le b)
    (ok : search r s (format e).big m v off d raises = true) :
    Searched r s (format e).big m v off d raises := by
  apply (TypedArrays.Search.run_iff (faithful image access m v off)).mp
  exact Prod.ext (of_decide_eq_true ok) rfl
end JsProof.Test262.TypedRABLocate
