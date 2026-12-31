import ObjectIntlTemporalZoneRender

/-!
Connect the literal property probes to ordinary dense arrays and fresh
data properties. These are separate heaps for separate formatting calls.
An index k of an item always points to object 1+k, including the source
attribute only on the range path.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TemporalZone
open Values (Text)
open DatePlain (Shape)
open Options (ascii)
open NumberSpan (Origin Item)

open TemporalWall (heap Binding)
open DateFraction (inspect)

def Readable (pair : Bool) (ps : List Item) :=
  ps.length ≤ Arrays.maxLength ∧ ∀ k p, ArrayJoin.item ps k = some p →
    Binding (heap pair ps) pair k p ∧
    inspect (heap pair ps) (1+k) (Options.field "value") (NumberSpan.textValue p.value)

theorem readable {ps : List Item} (small : ps.length ≤ Arrays.maxLength) (r) : Readable r ps :=
  ⟨small,fun _ _ hit => TemporalWall.bound hit small r⟩

theorem controls (g : Gaps) (r : Bool) :
    Readable r (shortTime g r) ∧ (r = true → Readable true (shortDate g)) ∧
    observed g r = some (selectedGaps g r) := by
  refine ⟨readable ?_ r,fun _ => readable ?_ true,selected g r⟩
  · cases r
    · exact (by decide +kernel : (5 : Nat) ≤ Arrays.maxLength)
    · exact (by decide +kernel : (9 : Nat) ≤ Arrays.maxLength)
  · exact (by decide +kernel : (11 : Nat) ≤ Arrays.maxLength)

theorem length_bound (r a) : (rows codes r a).length ≤ 21 := by
  rcases a with ⟨s,b⟩
  cases r <;> cases s <;> cases b <;> decide +kernel

theorem component (g r a) : Readable r (rows g r a) := by
  apply readable
  rw [← records,List.length_map]
  exact Nat.le_trans (length_bound r a) (by decide +kernel)

end JsProof.Objects.Intl.TemporalZone
