import Test262TypedSetOffsetSetup
import Test262TypedSetOffsetOrdinary

/-!
Bind each row to the enclosing declaration environment. A typed source
is propagated across all calls, independently of endianness. Direct and
array-like source rows use ordinary LengthOfArrayLike and integer keys.
All successful method completions at the result phase return undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetOffset
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout target targetId)
open KeyedTable.Read (Reader take text datum)
open ByteConversions (Column atIndex)
open Assignments (ascii)
open TypedCallback.Read (family binding same finish)
open TypedSetStore (Hooks State Memory)
open TypedArrays.Transfer (Context End Ops Runs rawOps rawCopy remote)
open TypedSetStore (Concrete Representative image)
open DataViews (Bytes)
open TypedSetTables (Entry Source)

def checkRow (k : Family) (s : Supply) (r : Row) : Bool :=
  match s,r.fromArg,r.result with
  | .inlineArray,.literal xs,false => r.plain k (ordinary false xs)
  | .pair xs _,.first,true => r.plain k (ordinary false xs)
  | .pair _ xs,.second,true => r.plain k (ordinary true xs)
  | .fixed xs,.first,false => r.typed k xs
  | _,_,_ => false

inductive Invoked (k : Family) (e : Element) (f : Factory) (le : Bool) (src : Bytes)
    (r : Row) : Supply → Prop where
  | literal : r.fromArg = .literal xs → r.result = false →
      Ordinary r k (ordinary false xs) e f → Invoked k e f le src r .inlineArray
  | first : r.fromArg = .first → r.result = true →
      Ordinary r k (ordinary false xs) e f → Invoked k e f le src r (.pair xs ys)
  | second : r.fromArg = .second → r.result = true →
      Ordinary r k (ordinary true ys) e f → Invoked k e f le src r (.pair xs ys)
  | typed : r.fromArg = .first → r.result = false →
      Written r xs e f le src → Invoked k e f le src r (.fixed xs)

variable {k : Family} {e : Element} {f : Factory} {flags : Features}
  {half le : Bool} {s : Supply} {src : Bytes} {r : Row} {rs : List Row}

theorem invoked (ok : checkRow k s r = true) (group : k ≠ .all)
    (seen : e ∈ k.elements half) (chosen : f ∈ factories .mutable flags)
    (made : s.ready e f le src) : Invoked k e f le src r s := by
  unfold checkRow at ok
  split at ok
  · next supply arg result =>
      exact .literal arg result (ordinary_run ok group seen chosen)
  · next supply arg result =>
      exact .first arg result (ordinary_run ok group seen chosen)
  · next supply arg result =>
      exact .second arg result (ordinary_run ok group seen chosen)
  · next supply arg result =>
      exact .typed arg result (written ok made seen chosen)
  · cases ok

inductive Series (k : Family) (e : Element) (f : Factory) (le : Bool) (h : Bytes)
    (s : Supply) : List Row → Prop where
  | done : Series k e f le h s []
  | next {item : Row} {tail : List Row} : Invoked k e f le h item s →
      Series k e f le h s tail → Series k e f le h s (item :: tail)

theorem complete (ok : rs.all (checkRow k s) = true) (group : k ≠ .all)
    (seen : e ∈ k.elements half) (chosen : f ∈ factories .mutable flags)
    (made : s.ready e f le src) : Series k e f le src s rs := by
  induction rs with
  | nil => exact .done
  | cons r rs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .next (invoked ok.1 group seen chosen made) (ih ok.2)
end JsProof.Test262.TypedSetOffset
