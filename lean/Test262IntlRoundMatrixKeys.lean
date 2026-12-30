import Test262IntlRoundMatrixSyntax
import ObjectIntlResultEnumerable
import ObjectArrayDenseTrace

/-!
Object.keys on the ordinary dictionary and dense forEach traversals of
its result and the outer list. Each lookup is parameterized by record
references so that reading options and reading the expected data can share
one key order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRoundMatrix
open Values Objects


open Objects.Intl.ResultTable (Good Names result own)
open Objects.ArrayCallback.Dense (buffer ops events request)
open Enumerate (ordinary spelling)

def keys (p : Program) := p.map Row.key
def names := modes.map Mode.label

def factory : Arrays.Factory Unit := ⟨none,fun _ s => s⟩

def Iterated (h : Heap Unit) (i : ObjectId) (ks : Names) :=
  ∀ call fn, ArrayCallback.Executes (ops call fn (fun _ => true)) h
    (request i fn) ⟨.normal .undef,h,events i fn 0 (ks.map spelling)⟩

theorem iterated {ks : Names} (good : Good ks) {h : Heap Unit} {i : ObjectId}
    (node : h.node i = some (buffer none (ks.map spelling))) : Iterated h i ks := by
  intro call fn
  exact ArrayCallback.Dense.executes call fn node (by rw [List.length_map]; exact good.fits)
    ((Values.checked_all ..).mpr fun _ _ => rfl)

def KeyList (ks : Names) : Prop :=
  ∀ (fill : Text → Objects.Value) {h : Heap Unit} {i : ObjectId},
    h.node i = some (result fill ks) → ∀ call,
    ∃ out j, Enumerate.Enumerates (ordinary factory call Assign.noBox)
      h (.enumerable .keys) (.object i) out ∧ out.result = .normal j ∧
      out.heap.node i = some (result fill ks) ∧ Iterated out.heap j ks

theorem enumerated {ks : Names} (good : Good ks) : KeyList ks := by
  intro fill h i node call
  obtain ⟨out,j,ran,returned,made⟩ := good.visible node factory call Assign.noBox
  obtain ⟨o,alive,built⟩ := made.shape
  have small : ((ks.map spelling).map some).length ≤ Arrays.maxLength := by
    rw [List.length_map,List.length_map];exact good.fits
  rw [Arrays.literal,ite_eq_left small,List.length_map] at built
  cases built
  exact ⟨_,_,ran,returned,made.preserves node,iterated good alive⟩

def Reads (ks : Names) (k : Text) :=
  ∀ (fill : Text → Objects.Value) {h : Heap Unit} {i},
    h.node i = some (result fill ks) → ∀ call,
    Get call h i (.string k) (.object i) 1 (.normal (fill k),h)

theorem indexed {ks : Names} {k : Text} (inside : k ∈ ks) : Reads ks k :=
  fun fill {_ _} node _ => ⟨_,.own node (own inside fill),.data⟩

theorem modeNames : Good names := Intl.ResultTable.admitted rfl

theorem index {r} {p : Program} (inside : r ∈ p) : r.key ∈ keys p := by
  induction inside with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem present (m : Mode) : m.label ∈ names := by
  cases m with
  | more => exact .head _
  | less => exact .tail _ (.head _)
  | auto => exact .tail _ (.tail _ (.head _))

end JsProof.Test262.IntlRoundMatrix
