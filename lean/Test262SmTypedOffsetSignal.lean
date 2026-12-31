import Test262SmTypedOffsetFrame

/-!
An actual store of positive one precedes both sorts. Each call returns its receiver and keeps every marker byte. A successful comparison after the first call is a separate observation from the one after the second.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedOffset
open Objects
open Values (Number Datum)
open GeneratorMeta (flag key num V unpack repack guarded)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take)
open TypedArrayStates (target targetId bufferId Layout)
open TypedArrays (Element Witness)
open TypedColumn (Writes Normalized)
open ByteConversions (Column atIndex)
open DataViews (Encoding Update Admits History replay)
open TypedArrayIndex (Snapshot region)
open SmTypedShell (Ctor roster)
open SmTypedClone (Each each_iff numeric)

open SmTypedDense (Numeric Completed blank)
open SmTypedSeries (cell)
open TypedArrays.Region (Constructed)
open DataViews (Bytes zeros Span Stores toIndex)
open SmTypedAcross (Width Fits)


open SmTypedSeries (Positioned position)
open TypedSort (Completes snap)
open TypedArrayIndex (Valid)

structure Marked (a : Witness) (le : Bool) (s : History) : Prop where
  present : Valid a (.ofNat 0) 0
  one : ∀ pick, Admits pick s → (snap a le s pick).value 0 = .primitive (cell 1)

structure Checked (a : Witness) (le : Bool) (s : History) : Prop where
  existsEncoding : Admits Update.word s
  read : ∀ pick, Admits pick s → TypedWith.fetches (snap a le s pick) 0 (cell 1)
  same : Harness.same (cell 1) (cell 1) = true

variable {a b : Witness} {le : Bool} {s t u : History}

theorem set (ok : Numeric a.view.element) (one : a.length = some 1) (le : Bool) :
    ∃ s, Positioned a le [cell 1] [] s ∧ Marked a le s := by
  have norm : Normalized a.view.element [cell 1] [cell 1] :=
    .cons (TypedSortStable.exact (TypedSortStable.lossless ok.allowed) (by decide : 1 < 128)) .nil
  obtain ⟨s,done⟩ := position (w:=a) (le:=le) (s:=[]) (xs:=[cell 1]) one (by decide) norm
    (fun _ h => by cases h)
  have proof := done.state.read
  exact ⟨s,done,(proof _ done.existsEncoding 0 (cell 1) rfl).1,
    fun pick allowed => (proof pick allowed 0 (cell 1) rfl).2.1⟩

theorem Marked.preserved (earlier : Before a b) (start : Marked a le s)
    (writes : Writes b le i xs ys s t) : Marked a le t := by
  refine ⟨start.present,?_⟩
  intro pick allowed
  have read := start.one pick (fun _ mem => allowed _ (writes.extends mem))
  change (TypedArrayResize.format a.view.element).decode
    ((region a le 0).read (replay pick t)) = _
  rw [front earlier writes pick]
  exact read

theorem Marked.check (m : Marked a le s) (ok : Admits Update.word s) : Checked a le s := by
  refine ⟨ok,?_,(Harness.same_iff ..).mpr rfl⟩
  intro pick yes S call h fuel
  have proof := TypedSearch.key_proof (by decide : 0 < 10)
  have got := (TypedArrayIndex.present (a:=snap a le s pick) proof.canonical
    m.present h fuel).2.2 call (.object a.id)
  rw [m.one pick yes] at got
  exact got

structure Twice (a b : Witness) (n : Nat) (le : Bool) (s t u : History) : Prop where
  mark : Positioned a le [cell 1] [] s
  first : Completed b n le s t
  left : Checked a le t
  second : Completed b n le t u
  right : Checked a le u

theorem twice (apart : Before a b) (x : Numeric a.view.element) (y : Numeric b.view.element)
    (one : a.length = some 1) (count : b.length = some n) (small : n ≤ 1024) (le : Bool) :
    ∃ s t u, Twice a b n le s t u := by
  obtain ⟨s,set,marker⟩ := set x one le
  have ready := SmTypedDense.initial y small count set.state.valid
    (fun pick _ i _ => tail_zero apart set.writes pick i)
  obtain ⟨t,first⟩ := SmTypedDense.sorted y ready
  have left := Completes.identity first
  have after := Marked.preserved apart marker left.2.written
  obtain ⟨u,second⟩ := SmTypedDense.sorted y first.reads
  have right := Completes.identity second
  have final := Marked.preserved apart after right.2.written
  exact ⟨s,t,u,set,first,after.check left.2.admissible,second,final.check right.2.admissible⟩

end JsProof.Test262.SmTypedOffset
