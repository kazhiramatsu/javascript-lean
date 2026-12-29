import Test262TypedSwaps

/-! A zero-filled backing store stays byte-for-byte zero after every swap.
This permits reusing the same buffer with a different element type. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSwaps
open Values Objects
open TypedArrays (Element Witness)
open TypedArrays.Mirror (window upper exchange)
open TypedArrayIndex (Snapshot region successive)
open TypedColumn (Writes Normalized lane)
open ByteConversions (Column atIndex)
open DataViews (Update History Encoding Admits replay)
open TypedSearch (KeyProof)

def zero (e : Element) : Datum := if TypedArrayWrite.isBig e then .big 0 else .number .posZero

structure Blank (s : History) : Prop where
  valid : ∀ u ∈ s, u.Valid
  clean : ∀ pick, Admits pick s → ∀ id pos, replay pick s id pos = 0

variable {w : Witness} {le : Bool} {a : Row} {s t : History} {n i : Nat}

theorem blank : Blank [] := ⟨fun _ h => (by cases h),fun _ _ _ _ => rfl⟩

set_option exponentiation.threshold 4096 in
theorem codec (e : Element) :
    TypedArrayWrite.scalar (TypedArrayWrite.isBig e) (zero e) = some (.normal (zero e)) ∧
    (TypedArrayResize.format e).encode (TypedArrayIndex.converted e (zero e)) = some (0,false) ∧
    TypedArrayResize.zeroValue e = .primitive (zero e) := by
  cases e <;> decide +kernel

theorem exact_zero (e : Element) : lane e (zero e) = some (zero e) :=
  TypedColumn.lane_iff.mpr (.primitive (codec e).1 (codec e).2.1
    ((TypedArrayResize.codec e).2.1.trans (codec e).2.2))

theorem Blank.cells (before : Blank s) (w : Witness) (le : Bool) (n : Nat) :
    Cells w le n (fun _ => zero w.view.element) s := by
  refine ⟨before.valid,fun _ _ => exact_zero _,?_⟩
  intro pick allowed i _
  change (TypedArrayResize.format w.view.element).decode
    (DataViews.pack (replay pick s w.view.buffer) le (region w le i).start w.view.element.bytes) = _
  rw [DataViews.pack_zero (before.clean pick allowed w.view.buffer)]
  exact ((TypedArrayResize.codec _).2.1.trans (codec _).2.2)

theorem Blank.store (before : Blank s)
    (written : Writes w le i [zero w.view.element] [zero w.view.element] s t) :
    Blank t := by
  refine ⟨written.valid before.valid,?_⟩
  cases written with
  | cons convert encode _ tail =>
    cases (codec _).1.symm.trans convert
    cases (codec _).2.1.symm.trans encode
    cases tail
    intro pick allowed id pos
    let u := TypedColumn.update w le i 0 false
    have canonical : pick u = 0 := (allowed u (.head _)).1 rfl
    have prior : Admits pick s := fun a mem => allowed a (.tail _ mem)
    change u.span.write (pick u) (replay pick s) id pos = 0
    rw [canonical,DataViews.Span.write]
    split
    · rw [DataViews.octet,Nat.zero_div];rfl
    · exact before.clean pick prior _ _

theorem Steps.blank (run : Steps w le n i s t) (size : w.length = some n)
    (before : Blank s) : Blank t := by
  induction run with
  | done => exact before
  | more go pair _ ih =>
    obtain ⟨lo,hi,x,y,r,left,right,_,one,_,two⟩ := pair
    have inputs := before.cells w le n
    have inside := TypedArrays.Mirror.lower_lt go
    have eq1 := Gets.unique before.valid left (inputs.gets (Nat.le_refl _) size lo inside)
    have eq2 := Gets.unique before.valid right (inputs.gets (Nat.le_refl _) size hi
      (TypedArrays.Mirror.inside inside))
    subst x y
    exact ih ((before.store one).store two)

end JsProof.Test262.TypedSwaps
