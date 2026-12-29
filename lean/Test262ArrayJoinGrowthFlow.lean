import Test262ArrayJoinGrowthBorrow

/-!
Derive a complete array-method execution and uniqueness of result
from a successful fold, the inherited length and the post-hook column.
The visit count is the pre-hook length even for a missing suffix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayJoinGrowth
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column)
open ArrayJoin (Plan Visits)
open TypedRange (Indexed)
open TypedJoin (fold)
open TypedJoinDetach (initial changed source)
open TypedArrayResize (format)

open ArrayJoin (Executes)

def Executed (w : Witness) (a : Snapshot) (s out : Text) (n : Nat) :=
  w.id = a.record.id ∧ w.view = a.record.view ∧
  TypedGetter.Returned (layout w) w.capacity .length (TypedArrayBrands.number n) ∧
  ArrayJoin.prepare (ops w a s) initial (.object w.id) source =
    some (.normal ⟨w.id,n,s⟩,changed) ∧
  Executes (ops w a s) initial (.object w.id) source (.normal out,changed) n ∧
  ∀ other cost, Executes (ops w a s) initial (.object w.id) source other cost →
    other = (.normal out,changed) ∧ cost = n

theorem executed {w : Witness} {a : Snapshot} {xs : Column} {s out : Text} {n m : Nat}
    (obj : w.id = a.record.id) (view : w.view = a.record.view)
    (live : w.capacity = .live m) (old : w.length = some n) (small : n ≤ 10)
    (count : xs.length = n)
    (valid : Strings.allowed s = true) (read : Indexed a.record a.little a.bytes xs)
    (output : fold s 0 [] xs = some out) : Executed w a s out n := by
  have getter := getLength w m live
  rw [lengthValue,old] at getter
  have setup : ArrayJoin.prepare (ops w a s) initial (.object w.id) source =
      some (.normal ⟨w.id,n,s⟩,changed) := by
    apply ArrayJoin.snapshot_iff.mpr
    exact ⟨initial,initial,rfl,captured old (Nat.le_trans small (by decide)),
      TypedJoinDetach.delimiter s a valid⟩
  have trace := TypedJoin.visited (h:=changed) (conv:=TypedJoinDetach.coercion s)
    (TypedJoin.readFrom (a:=a) read) (Nat.zero_add _).symm output
  rw [count,← obj] at trace
  have hit : Executes (ops w a s) initial (.object w.id) source (.normal out,changed) n :=
    .ready setup (lift trace (Nat.le_trans small (by decide)))
  refine ⟨obj,view,getter,setup,hit,?_⟩
  intro other cost alt
  have same := alt.deterministic hit
  subst other
  obtain ⟨p,h,values,found,_,_,steps,_⟩ := ArrayJoin.normal_result alt
  rw [setup] at found
  cases found
  exact ⟨rfl,steps⟩
end JsProof.Test262.ArrayJoinGrowth
