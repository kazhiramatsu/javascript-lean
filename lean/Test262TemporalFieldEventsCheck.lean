import Test262TemporalFieldEventsRead

/-!
Check the receiver separately from the field bag. The getter closures,
when installed, carry the original time components. The updated values
come from the new fields alone. Additional, options-only observations
are restricted to static factory calls.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFieldEvents
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalLex (Reader take word string endTest)
open TemporalInvalid (Realm Site Live Ready New MemberLookup Enters)
open TemporalBagEvents (Bag Scalar Events Hint Steps Reads events verify results checkLog log_eq)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Part TypeErrorInfo Global Caught)
open Rounding (Civil)

def observed (ns : List Nat) (v : Payload) : Bool :=
  ns.isEmpty || match v with
  | .dateTime _ t => decide (ns = [t.hour,t.minute,t.second,t.millisecond,t.microsecond,t.nanosecond])
  | _ => false

def begins (f : Family) : Option Instance → Bool
  | none => true
  | some i => i.input.evaluate.any (fun v => decide (v.family = f) && observed i.observed v)

inductive Start (f : Family) : Option Instance → Prop where
  | factory : Start f none
  | update {i : Instance} {v} : i.input.evaluate = some v → i.input.Valid v →
      v.family = f → observed i.observed v = true → Start f (some i)

theorem started {f i} (ok : begins f i = true) : Start f i := by
  cases i with
  | none => exact .factory
  | some i =>
    rw [begins] at ok
    cases hit : i.input.evaluate with
    | none => rw [hit] at ok; cases ok
    | some v =>
      rw [hit] at ok
      dsimp only [Option.any] at ok
      rw [Bool.and_eq_true,decide_eq_true_eq] at ok
      exact .update hit (TemporalConstruct.valid hit) ok.1 ok.2

def check (p : Program) :=
  p.site.target.admitted && begins p.family p.instanceArg &&
  traced p.family p.update p.fields p.early && accepted p.family p.update p.options p.later &&
  (computed p.family p.update p.fields).isSome &&
  (p.extra.isEmpty || !p.update) && p.extra.all (fun x => (extra p.family x).isSome)

structure Evaluation (p : Program) (v : Payload) : Prop where
  target : p.site.target.Listed
  source : Start p.family p.instanceArg
  prefixLog : Reads p.fields (accesses p.family p.update)
    (results p.fields (accesses p.family p.update)) p.early
  opts : Settings p.family p.update p.options p.later
  result : Resolved p.family p.update p.fields v
  only : p.extra = [] ∨ p.update = false
  sources : ∀ x, x ∈ p.extra → ∃ y, Source p.family x y

theorem present {α} {x : Option α} (h : x.isSome = true) : ∃ y, x = some y := by
  cases x with
  | none => cases h
  | some v => exact ⟨v,rfl⟩

theorem every {xs : List Extra} {fn : Extra → Bool}
    (ok : xs.all fn = true) (x : Extra) (hit : x ∈ xs) : fn x = true := by
  induction xs with
  | nil => cases hit
  | cons y ys ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    cases hit with
    | head => exact ok.1
    | tail _ m => exact ih ok.2 m

theorem evaluated {p} (ok : check p = true) : ∃ v, Evaluation p v := by
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    List.isEmpty_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨listed,start⟩,pref⟩,opt⟩,out⟩,mode⟩,extras⟩ := ok
  obtain ⟨v,h⟩ := present out
  refine ⟨v,TemporalBuiltin.listed listed,started start,accessed pref,settings opt,
    resolved h,mode,?_⟩
  intro x m
  obtain ⟨y,good⟩ := present (every extras x m)
  exact ⟨_,extraChecked good⟩

end JsProof.Test262.TemporalFieldEvents
