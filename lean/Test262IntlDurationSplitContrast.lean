import Test262IntlDurationSplitRun

/-!
A conditional projection of the host observations. This does not
attribute an algorithm to any engine. Given the three observed exceptions
on valid subsecond pairs, locate the first differing source assertion.
The normative proof and all arithmetic are independent of this hypothesis.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationSplit
open Values Objects


open Intl.Duration
open IntlDurationTime (Period periods)

def frontier : Trial := ⟨.milliseconds,[.microseconds,.nanoseconds]⟩

def trials : List (Bool × Bool) := [(false,false),(false,true),(true,false),(true,true)]

def observed (q : Trial) (more _neg : Bool) : Bool :=
  if q.largest.sub.isSome then false else !more

def judgment (q : Trial) (mode : Bool × Bool) : Bool :=
  ((point q.final.parts mode.1).record mode.2).valid

def agreements (q : Trial) : List Bool :=
  decide (q.final.remaining = 0) ::
    trials.map (fun a => decide (judgment q a = observed q a.1 a.2))

def prefixCount (qs : List Trial) :=
  ((qs.flatMap agreements).takeWhile id).length

def atTrial : Nat → List Trial → Option Trial
  | _,[] => none
  | 0,q::_ => some q
  | n+1,_::qs => atTrial n qs

theorem contrast {p : Program} (standard : Passed p) :
    atTrial 18 (schedule p.units) = some frontier ∧
    frontier.final.parts.read .milliseconds = 9007199254740990976 ∧
    frontier.final.parts.read .microseconds = 1023999 ∧
    frontier.final.parts.read .nanoseconds = 999 ∧
    judgment frontier (false,false) = true ∧ observed frontier false false = false ∧
    prefixCount (schedule p.units) = 91 ∧
    (schedule p.units).filter (fun q => q.largest.sub.isSome) =
      [frontier,⟨.milliseconds,[.nanoseconds]⟩,⟨.microseconds,[.nanoseconds]⟩] := by
  rw [standard.inputs]
  exact ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,
    by kernel_rfl,by kernel_rfl⟩

end JsProof.Test262.IntlDurationSplit
