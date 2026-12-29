import Test262TypedSortDetachRead
import Test262TypedSortDetachFlow

/-!
A diagnostic, not a lower bound on the implementation-defined comparison
schedule. Every nonempty allowed schedule reaches the source assertion
with the expected flag. The empty one cannot satisfy it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortDetach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open ByteConversions (Column)
open Buffers.Lock (Buffer detach detached_again)
open TypedArrays.Order (Query Allowed)
open TypedArrays.Order.Abort (issue)
open TypedCtorNew (Source Made)
open TypedArrayStates (Layout targetId target)
open TypedSpeciesDestination (zero)
open TypedArraySetup (tracks maximum)

open TypedSpan (Every every)

def verify (p : Program) := decide (1 < p.count ∧ p.count ≤ 10 ∧ p.expecting = true)

structure Diagnostic (p : Program) : Prop where
  possible : ∀ e, ∃ qs, Allowed (cells p.count e) qs ∧ qs ≠ []
  empty : ∀ b s, Schedule ⟨b,false⟩ [] s → s.called ≠ p.expecting
  all : ∀ flags : Features, flags.immutable = false → ∀ half le,
    Every (fun f => Visits (fun e => Run p.count e f le p.expecting)
      (Family.numeric.elements half)) (TypedCtorNew.options true flags)

theorem verified {p : Program} (ok : verify p = true) : Diagnostic p := by
  obtain ⟨two,small,yes⟩ := of_decide_eq_true ok
  refine ⟨?_,?_,?_⟩
  · intro e
    cases eq : p.count with
    | zero => rw [eq] at two;exact False.elim (Nat.not_lt_zero _ two)
    | succ n =>
      refine ⟨[(.primitive (zero e),.primitive (zero e))],?_,by intro h; cases h⟩
      rw [cells,List.replicate_succ]
      intro q h
      cases h with
      | head => exact ⟨.head _,.head _⟩
      | tail _ missing => cases missing
  · intro b s empty
    rw [silent empty,yes];intro h;cases h
  · intro flags off half le
    rw [yes]
    refine every fun f mem => TypedArrayFamily.visits_iff.mpr ?_
    intro e present
    exact run small ((Family.admitted _ _ _).mp present).1 off mem le

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Diagnostic p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedSortDetach
