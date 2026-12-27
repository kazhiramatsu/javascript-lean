import Test262StringCallableTrace

/-! Successful observations certify the functional branch of the
actual replacement dispatch and the two counters in its terminal state.
The call count is derived from the original non-overlapping matches. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.StringCallable
open Objects
open Values (Text Number)
open StringScripts (World State)
open Strings.Replacement (Mode positions)
abbrev Trace := Strings.Functional.Trace State

structure Program where
  mode : Mode
  subject : Text
  query : Text
  body : Body
  calls : Nat
  poisoned : Nat
  expected : Text
  deriving Repr, Lean.ToExpr

abbrev Observed (p : Program) (out : Trace) :=
  out.heap.extra.count "called" = p.calls ∧
  out.heap.extra.read "called" = some (.primitive (.number (.ofNat p.calls))) ∧
  out.heap.extra.count "poisoned" = p.poisoned ∧
  out.heap.extra.read "poisoned" = some (.primitive (.number (.ofNat p.poisoned))) ∧
  out.result = .normal p.expected

def observe (p : Program) (out : Trace) := decide (Observed p out)

def check (p : Program) :=
  Strings.allowed p.subject && Strings.allowed p.query && Strings.allowed p.body.result &&
  match StringCast.primitive base (text p.query) symbol with
  | some (.normal .undef,t) =>
    match Strings.Functional.run (library p.body) p.mode (job p.subject p.query) t with
    | some out => observe p out
    | none => false
  | _ => false

structure Completed (p : Program) (t : World) (out : Trace) : Prop where
  dispatched : Strings.Replacement.Dispatched .es2025 (ops p.body)
    (request p.mode p.subject p.query) base out
  callbacks : Strings.Functional.Executed (library p.body) p.mode (job p.subject p.query) t out
  observed : Observed p out
  attempts : out.attempted = positions p.mode p.subject p.query
  count : p.calls = out.attempted.length
  poison : p.poisoned = 0
  objects : out.heap.nodes = t.nodes

structure Verified (p : Program) : Prop where
  listed : StringReplace.Listed p.mode
  descriptor : StringReplacer.Installed start fn Conversion.toStringKey blocked (start.put base)
  harmful : Strings.Coerced (library p.body) base (.object fn) .string
    (library p.body).codec.asText (.throwValue (text p.body.reason),thrown)
  complete : ∃ t out, Completed p t out

theorem dispatched {p : Program} {t : World} {out : Trace}
    (subject : Strings.allowed p.subject = true) (query : Strings.allowed p.query = true)
    (get : StringCast.primitive base (text p.query) symbol = some (.normal .undef,t))
    (run : Strings.Functional.Executed (library p.body) p.mode (job p.subject p.query) t out) :
    Strings.Replacement.Dispatched .es2025 (ops p.body)
      (request p.mode p.subject p.query) base out := by
  refine ⟨t,gate _ _ _ get,
    .value (Strings.coerce_iff.mp (Strings.MatchCreation.primitive subject _ _))
      (.value (Strings.coerce_iff.mp (Strings.MatchCreation.primitive query _ _)) ?_)⟩
  rw [Strings.Replacement.Selected,ite_eq_left (by rfl)]
  exact run

theorem verified (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨subject,query⟩,good⟩,done⟩ := ok
  split at done
  next t get =>
    split at done
    next out hit =>
      have ran := Strings.Functional.run_iff.mp hit
      have same : Observed p out := of_decide_eq_true done
      obtain ⟨sites,past,_⟩ := ran.complete same.2.2.2.2
      obtain ⟨calls,skipped,nodes⟩ := counted good past
      have first : t.extra.count "called" = 0 := by rw [StringScripts.State.count,lookup get];rfl
      have second : t.extra.count "poisoned" = 0 := by rw [StringScripts.State.count,lookup get];rfl
      rw [first,Nat.zero_add] at calls
      rw [second] at skipped
      exact ⟨StringReplace.listed _,installed.2.2.1,(hypothetical p.body).2.2.1,
        t,out,dispatched subject query get ran,ran,same,
        (Strings.Replacement.positions_iff.mpr sites).symm,same.1.symm.trans calls,
        same.2.2.1.symm.trans skipped,nodes⟩
    next => cases done
  next => cases done

end JsProof.Test262.StringCallable
