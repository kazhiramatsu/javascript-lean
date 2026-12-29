import Test262TypedJoinFormatText

/-!
Prove the two independent join executions have exactly the same
result. The dense path gets its length property before conversion.
The typed path uses the already validated internal length.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedJoinFormat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take number Reader)
open TypedJoin (Separator argument convert initial)
open TypedCallback.Read (binding)
open Assignments (ascii)
open TypedWindow (Memory Event)
open ArrayJoin (item)
open TypedArrayIndex (Snapshot)
open TypedJoin (strings codec)

variable {a : Snapshot} {r : Format} {d : Separator} {ns : List Number} {xs : List Text}
  {h t u : Memory} {sep : Text}

theorem aligned_array (d : Separator) (h : Memory) (small : (words r ns).length ≤ 10) :
    ArrayJoin.Aligned (byArray r d (words r ns)) h arrayId 0 (words r ns) := by
  intro i s hit
  obtain ⟨n,_,eq⟩ := formatted hit
  subst s
  have bound := Nat.le_trans small (show 10 ≤ Arrays.maxLength by decide)
  have got := ArrayJoin.Dense.indexed asText bound hit arrayId h
  rw [Nat.zero_add]
  exact ⟨ArrayJoin.read_normal.mpr ⟨_,h,got,text_element r d h _ (r.valid n)⟩,r.short n⟩

theorem aligned_typed (r : Format) (d : Separator) (t : Memory)
    (source : TypedJoin.ReadFrom a 0 (ns.map Datum.number)) :
    ArrayJoin.Aligned (byTyped r d a) t a.record.id 0 (words r ns) := by
  intro i s hit
  obtain ⟨n,atI,eq⟩ := formatted hit
  subst s
  have got := source i (.number n) atI _ t
  exact ⟨ArrayJoin.read_normal.mpr ⟨_,t,got,rfl⟩,r.short n⟩

def output (r : Format) (sep : Text) (ns : List Number) :=
  ArrayJoin.render sep 0 [] (words r ns)

structure Matches (a : Snapshot) (r : Format) (d : Separator) (ns : List Number)
    (h t u : Memory) (sep : Text) : Prop where
  dense : ArrayJoin.Executes (byArray r d (words r ns)) h (.object arrayId) (argument d)
    (.normal (output r sep ns),t) (words r ns).length
  typed : TypedArrays.Join.Joined (byTyped r d a) a.record t (argument d)
    (.normal (output r sep ns),u)

theorem matched (r : Format) (ok : supported d = true) (small : ns.length ≤ 10)
    (size : a.record.length = some ns.length)
    (source : TypedJoin.ReadFrom a 0 (ns.map Datum.number))
    (narrow : sep.length ≤ 128)
    (first : divide d h = some (.normal sep,t))
    (second : divide d t = some (.normal sep,u)) :
    Matches a r d ns h t u sep := by
  have same : (words r ns).length = ns.length := List.length_map _
  have count : (words r ns).length ≤ 10 := same.symm ▸ small
  have length : a.record.length = some (words r ns).length := size.trans (congrArg some same.symm)
  have dense : ArrayJoin.delimiter (byArray r d (words r ns)) h (argument d) =
      some (.normal sep,t) := (delimiter r ok h _).trans first
  have typed : ArrayJoin.delimiter (byTyped r d a) t (argument d) =
      some (.normal sep,u) := (delimiter r ok t _).trans second
  have measure := ArrayJoin.Dense.prepared asText (Nat.le_trans count (by decide)) arrayId
    (showValue r d) dense
  exact ⟨.ready measure ((aligned_array _ _ count).begin narrow count),
    .live length (.normal typed ⟨_,(aligned_typed r d u source).begin narrow count⟩)⟩
end JsProof.Test262.TypedJoinFormat
