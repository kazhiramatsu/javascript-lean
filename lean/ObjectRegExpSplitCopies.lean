import ObjectRegExpSplitAppend
import ObjectRegExpResult

/-! ECMA-262 (2025) §22.2.6.14 step 19.d.iv.9. The capture
value is stored without conversion. A throwing Get leaves the heap
from that exact read, including earlier successful data properties.
The caller supplies only the count that can precede the limit. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpSplit
open RegExpExec (Ops)
open Outcome (after Follows)
open Assign (indexKey)

structure Cursor where
  prev : Nat
  index : Nat
  count : Nat

structure Request where
  subject : Values.Text
  full : Bool
  splitter : ObjectId
  array : ObjectId
  limit : Nat
  capacity : Nat

abbrev Reply (S : Type) := Outcome S (Option Cursor)

def resume (q : Request) (e n : Nat) : Option Cursor :=
  if n = q.limit then none else some ⟨e,e,n⟩

variable {S : Type} {ops : Ops S} {q : Request} {i e : Nat}

def copy (ops : Ops S) (q : Request) (i e : Nat) :
    Nat → Nat → Nat → Heap S → Option (Reply S)
  | 0,_,n,h => some (.normal (resume q e n),h)
  | k+1,j,n,h =>
    after (RegExpExec.get ops h i (indexKey j)) fun v t =>
      (append t q.array n v).bind (copy ops q i e k (j+1) (n+1))

inductive Copied (ops : Ops S) (q : Request) (i e : Nat) :
    Nat → Nat → Nat → Heap S → Reply S → Prop where
  | done : Copied ops q i e 0 j n h (.normal (resume q e n),h)
  | typeError : RegExpExec.Read ops h i (indexKey j) (.typeError,t) →
      Copied ops q i e (k+1) j n h (.typeError,t)
  | thrown : RegExpExec.Read ops h i (indexKey j) (.throwValue v,t) →
      Copied ops q i e (k+1) j n h (.throwValue v,t)
  | next : RegExpExec.Read ops h i (indexKey j) (.normal v,t) →
      Appended t q.array n v u → Copied ops q i e k (j+1) (n+1) u out →
      Copied ops q i e (k+1) j n h out

variable {h t : Heap S}

theorem copy_iff : copy ops q i e k j n h = some out ↔ Copied ops q i e k j n h out := by
  constructor
  · intro done
    induction k generalizing h j n with
    | zero => cases done;exact .done
    | succ k ih =>
      rw [copy,after] at done
      obtain ⟨⟨c,t⟩,read,rest⟩ := Assign.bind_some_iff.mp done
      cases c with
      | typeError => cases rest;exact .typeError (RegExpExec.read_iff.mp read)
      | throwValue => cases rest;exact .thrown (RegExpExec.read_iff.mp read)
      | normal v =>
        obtain ⟨u,push,tail⟩ := Assign.bind_some_iff.mp rest
        exact .next (RegExpExec.read_iff.mp read) (append_iff.mp push) (ih tail)
  · intro done
    induction done with
    | done => rfl
    | typeError read | thrown read => rw [copy,after,RegExpExec.read_iff.mpr read];rfl
    | next read pushed _ ih =>
      rw [copy,after,RegExpExec.read_iff.mpr read]
      dsimp only [Option.bind,Outcome.bind]
      rw [append_iff.mpr pushed]
      exact ih

theorem copied_count (ok : Copied ops q i e k j n h (.normal r,t)) :
    r = resume q e (n+k) := by
  induction k generalizing j n h with
  | zero => cases ok;rfl
  | succ k ih =>
    cases ok with
    | next _ _ tail =>
      rw [ih tail,Nat.succ_add,Nat.add_succ]

end JsProof.Objects.RegExpSplit
