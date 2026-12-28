import Test262RegExpAccessorThrow
import ObjectRegExpDispatchLaws

/-! The first throwing getter prevents later reads, RegExp allocation
and initialization. Calling the constructor as a function probes the
constructor field first. With new, source precedes flags. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpAccessor
open Objects
open StringScripts (World State matchKey)
open RegExpDispatch (Mode Choice)
open RegExpConstructor (sourceKey)
open Outcome (after abort)

def ops (ms : Methods) : RegExpConstructor.Ops State :=
  {RegExpMatch.nativeOps {} receiver none with getter := getter ms, original := fun _ => none}

def marked (h : World) : Bool :=
  match h.node receiver with
  | none => false
  | some o =>
    match o.own matchKey with
    | some (.data v true true true) => decide (v ≠ .undef) && Objects.Properties.truthy v
    | _ => false

theorem identified (ok : marked h = true) (ms : Methods) :
    (ops ms).strings.isRegExp h (.object receiver) = some (.normal true,h) := by
  unfold marked at ok
  split at ok
  next => cases ok
  next o node =>
    split at ok
    next v hit =>
      obtain ⟨given,yes⟩ := Bool.and_eq_true_iff.mp ok
      have read : RegExpFlags.Accessed (StringFlags.getter {}) StringFlags.accessor 3
          h receiver matchKey (.normal v,h) :=
        ⟨_,.own node hit,read_iff.mpr rfl⟩
      have same := StringFlags.match_value read (of_decide_eq_true given)
      rw [yes] at same
      exact same
    next => cases ok

def stop (ms : Methods) (h : World) : Mode → Option (ObjectId × World)
  | .call => issue ms h .ctor
  | .construct =>
    if search h receiver sourceKey 3 = some none then issue ms h .flags else issue ms h .source

inductive Stopped (ms : Methods) (h : World) : Mode → ObjectId → World → Prop where
  | ctor : Thrown ms h .ctor i u → Stopped ms h .call i u
  | source : Thrown ms h .source i u → Stopped ms h .construct i u
  | flags : Search h receiver sourceKey 3 none → Thrown ms h .flags i u →
      Stopped ms h .construct i u

theorem stopped (ok : stop ms h m = some (i,u)) : Stopped ms h m i u := by
  cases m with
  | call => exact .ctor (thrown ok)
  | construct =>
    rw [stop] at ok
    split at ok
    next absent => exact .flags (search_iff.mpr absent) (thrown ok)
    next => exact .source (thrown ok)

theorem Stopped.dispatched (path : Stopped ms h m i u) (yes : marked h = true)
    (slots : RegExpDispatch.Slots) :
    RegExpDispatch.Ran (ops ms) slots m h receiver .undef (.throwValue (.object i),u) := by
  have rx := identified yes ms
  cases path with
  | ctor bad => exact RegExpDispatch.ctor_error rx bad.access slots
  | source bad => exact RegExpDispatch.source_error rx rfl bad.access _ slots
  | flags none bad => exact RegExpDispatch.flags_error rx rfl ⟨_,none,.absent⟩ bad.access slots

theorem Stopped.interrupted (path : Stopped ms h m i u) (yes : marked h = true)
    (slots : RegExpDispatch.Slots) (later : Choice → World → Option (Outcome State A)) :
    after (RegExpDispatch.run (ops ms) slots m h receiver .undef) later =
      some (.throwValue (.object i),u) :=
  abort (RegExpDispatch.run_iff.mpr (path.dispatched yes slots)) later

theorem Stopped.fresh (path : Stopped ms h m i u) : h.node i = none := by
  cases path with
  | ctor bad | source bad | flags _ bad => exact bad.fresh

theorem Stopped.source_first (path : Stopped ms h .construct i u)
    (present : Search h receiver sourceKey 3 (some found)) : Thrown ms h .source i u := by
  cases path with
  | source bad => exact bad
  | flags none _ => cases (search_iff.mp present).symm.trans (search_iff.mp none)

theorem Stopped.deterministic (yes : marked h = true)
    (a : Stopped ms h m i u) (b : Stopped ms h m j t) : i = j ∧ u = t := by
  let empty : RegExpDispatch.Slots := fun _ => none
  have eq := RegExpDispatch.unique (a.dispatched yes empty) (b.dispatched yes empty)
  obtain ⟨err,same⟩ := Prod.mk.inj eq
  exact ⟨Objects.Value.object.inj (Objects.Completion.throwValue.inj err),same⟩

end JsProof.Test262.RegExpAccessor
