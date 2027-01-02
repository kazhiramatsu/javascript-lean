import FlowTypedReverseViews

/-! Reverse the full view and then the empty view of the same backing
store. The two results retain their distinct receiver identities. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedReverseComposition
open TypedReverse
open TypedArrayFamily (Family Factory Features)
open Objects.TypedArrays (Element Witness)
open Values (Datum)
open TypedArrayStates (bufferId targetId secondId)
open TypedArrayBrands (number)
open ByteConversions (Column atIndex)
open TypedSwapComposition (Reversed reversed_iff)
open Flow.Linear (Code)
open DataViewFlow (Trace)
variable {e : Element} {w : Witness} {le : Bool} {i id n m : Nat}
  {s t : Objects.DataViews.History} {len : Option Nat} {xs : Column}
  {q : TypedReverse.Plan} {p : Turn} {long : Bool} {es : List Element}
open TypedSwaps (Blank)
open TypedStorage (returned_iff)
open TypedSwapComposition (reverse)

def Result (e : Element) (le : Bool) (id n : Nat) (s t : Objects.DataViews.History) :=
  Entry (witness e id n) ∧
  Reversed (witness e id n) le n n (Cleared e) s t (.object id) ∧
  TypedStorage.Returned (layout e n) (.live capacity) .length (number n) ∧
  TypedStorage.Returned (layout e n) (.live capacity) .buffer (.object bufferId) ∧ Blank t

theorem result_iff : Result e le id n s t ↔ TypedReverse.Returned e le id n s t := by
  rw [Result,entry_iff,reversed_iff,returned_iff,returned_iff]
  exact ⟨fun ⟨a,b,c,d,v⟩ => ⟨a,b,c,d,v⟩,fun ok =>
    ⟨ok.entry,ok.result,ok.length,ok.buffer,ok.cleared⟩⟩

def Views (e : Element) (le : Bool) (s t : Objects.DataViews.History) :=
  Ready e targetId (full e) none ∧ Ready e secondId 0 (some 0) ∧
    Aliased e (full e) 0 ∧ (∃ r, Result e le targetId (full e) s r ∧
      Result e le secondId 0 r t) ∧ Blank t

theorem views_iff : Views e le s t ↔ Both e le s t := by
  rw [Views,ready_iff,ready_iff,aliased_iff]
  constructor
  · rintro ⟨a,b,c,⟨r,d,g⟩,h⟩
    exact ⟨a,b,c,⟨r,result_iff.mp d,result_iff.mp g⟩,h⟩
  · rintro ⟨a,b,c,⟨r,d,g⟩,h⟩
    exact ⟨a,b,c,⟨r,result_iff.mpr d,result_iff.mpr g⟩,h⟩

def run (le : Bool) (e : Element) : Code Objects.DataViews.History Unit :=
  let pick := Objects.DataViews.Update.word
  let m := full e
  (reverse (witness e targetId m) le pick m 0 (m/2)).bind fun _ =>
  (reverse (witness e secondId 0) le pick 0 0 (0/2)).bind fun _ => .done ()

theorem single (ok : Views e le s t) : Trace (run le e) s () t := by
  obtain ⟨_,_,_,⟨r,a,b⟩,_⟩ := ok
  obtain ⟨_,_,_,_,first,one⟩ := a.2.1
  obtain ⟨_,_,_,_,second,two⟩ := b.2.1
  exact Flow.VM.execution_iff.mpr (Flow.Runs.bind_iff.mpr
    ⟨_,r,Flow.VM.execution_iff.mp (one _ first),Flow.Runs.bind_iff.mpr
      ⟨_,t,Flow.VM.execution_iff.mp (two _ second),.done⟩⟩)

end JsProof.Test262.TypedReverseComposition
