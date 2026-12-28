import Test262RegExpWordResult

/-! Validation, lookup, matching, optional lastIndex update and result
allocation in order. Resuming after the single non-global result, or
after completion, executes no more RegExp matching code. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpWord
open Objects
open Strings.WordPattern (Cursor Step Reply Basic)
open ArraySearch (limit)
open Values (Text)
open StringScripts (World getter)

theorem character (ok : Basic u) : Text.Representable [u] := by
  refine ⟨Text.valid_singleton.mpr ?_,show 1 ≤ 9007199254740991 by decide⟩
  rcases ok with digit | upper | underscore | lower
  · exact Nat.lt_of_le_of_lt digit.2 (by decide)
  · exact Nat.lt_of_le_of_lt upper.2 (by decide)
  · subst u;decide
  · exact Nat.lt_of_le_of_lt lower.2 (by decide)

inductive Consulted (v : Objects.Value) (h : World) : Cursor → Prop where
  | inactive : Consulted v h .completed
  | nonGlobal : Consulted v h .afterSingle
  | active : Get getter h matcherId exec (.object matcherId) 2 (.normal v,h) → Builtin v →
      Reads h matcherId last (.primitive (.number (.ofNat n))) →
      ArraySearch.toLength (ArraySearch.truncate (.ofNat n)) = n →
      Consulted v h (.ready n)

structure Applied (v : Objects.Value) (g : Bool) (s : Text) (c : Cursor)
    (h : World) (r : Reply) (u : World) : Prop where
  method : Get getter h generatorId IteratorObjects.nextKey (.object generatorId) 2
    (.normal (.object RegExpIterator.nextId),h)
  receiver : IteratorObjects.accepts generatorId (.object generatorId) = true
  dispatch : Consulted v h c
  matching : Step g s c r
  effects : ∃ t, Updated v c h r.write r.after t ∧ Delivered g t r.item u
  preserved : Live v r.after u

variable {v : Objects.Value} {c : Cursor} {h : World} {s : Text} {g : Bool}

theorem consulted (live : Live v c h) (small : s.length ≤ limit) (valid : c.valid g s) :
    Consulted v h c := by
  cases c with
  | completed => exact .inactive
  | afterSingle => exact .nonGlobal
  | ready n =>
    exact .active live.reads.1 live.builtin live.reads.2
      (ArraySearch.length_nat (Nat.le_trans valid.1 small))

theorem delivered (live : Live v c h) (step : Step g s prior r) :
    ∃ t, Delivered g h r.item t ∧ Live v c t := by
  cases item : r.item with
  | undefined =>
    obtain ⟨t,endOfInput,next⟩ := reply live .undef true
    exact ⟨t,.endOfInput endOfInput,next⟩
  | result m =>
    obtain ⟨_,i,u,_,hit,rfl,_⟩ := step.confirmed item
    exact yielded live (character hit.character) s g i

theorem applied (live : Live v c h) (small : s.length ≤ limit) (valid : c.valid g s)
    (step : Step g s c r) : ∃ u, Applied v g s c h r u := by
  obtain ⟨t,updated,kept⟩ := live.updated valid step
  obtain ⟨u,result,after⟩ := delivered kept step
  exact ⟨u,live.method,IteratorObjects.accepts_iff.mpr rfl,
    consulted live small valid,step,⟨t,updated,result⟩,after⟩

end JsProof.Test262.RegExpWord
