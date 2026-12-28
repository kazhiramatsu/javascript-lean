import Test262RegExpSequenceArray

/-! Moving a pure text read across a write to a previously empty
Script cell is justified because that read could not have retrieved
a string from the overwritten cell. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSequence
open Objects
open TopLevel (Env globalWrite)
open RegExpSweep (Bound text)
open PrimitiveHome (key)

theorem ReadExpr.keep (read : ReadExpr e a s) (blank : Bound e k .undef) (v : Objects.Value) :
    ReadExpr (globalWrite e k v) a s := by
  cases read with
  | literal => exact .literal
  | @name x _ old =>
    have ne : key x ≠ k := by
      intro same
      subst k
      have eq := (old false).symm.trans (blank.read false)
      cases eq
    apply ReadExpr.name
    intro strict
    unfold Env.read
    have kept : (globalWrite e k v).target.own (key x) = e.target.own (key x) := Object.own_put_other _ ne _
    rw [kept]
    exact old strict

theorem Evaluated.keep (read : Evaluated e xs ys) (blank : Bound e k .undef) (v : Objects.Value) :
    Evaluated (globalWrite e k v) xs ys := by
  induction read with
  | nil => exact .nil
  | cons head _ tail => exact .cons (head.keep blank v) tail

end JsProof.Test262.RegExpSequence
