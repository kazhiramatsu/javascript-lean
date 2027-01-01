import FlowTemporalAccessorInput
import FlowCounterActions

/-!
Declare every name before the first initializer. A successful initialization
must write an uninitialized immutable slot. Once written, it is readable
and an assignment to the same slot still fails, even in sloppy mode.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalAccessorComposition
open Objects Objects.Temporal TemporalAccessor
open GeneratorMeta (V key)
open TopLevel (Env)
open TopLevel.Constants (Declared Pending Initialized)
open Projection (Scalar)
variable {S : Type} {w t u z : World S} {r : TemporalAccessor.Realm}
  {a : Row} {s : Site} {strict : Bool} {p : TemporalAccessor.Program}
  {sys : TemporalWorld.Machine S} {i : ObjectId} {v : Payload}
  {xs ys : List Row} {e f g : Env} {x : String} {k : Key} {global : Object}

open Flow.Counter
variable {ks : List Key} {value : V}

def reserve (strict : Bool) (k : Key) : Code Env Unit :=
  edit fun env => env.declare (.script strict) k .constant

def declareAll (strict : Bool) (ks : List Key) : Code Env Unit :=
  Flow.Series.compile (reserve strict) ks

theorem declared_iff :
    Trace (declareAll strict ks) e () f ↔ Declared strict ks e f := by
  induction ks generalizing e with
  | nil =>
    exact ⟨fun run => (by cases trace_iff.mp run; exact .nil),
      fun declared => by cases declared; exact trace_iff.mpr .done⟩
  | cons k ks ih =>
    change Trace (seq (reserve strict k) (declareAll strict ks)) e () f ↔ _
    rw [seq_iff]
    constructor
    · rintro ⟨_,step,more⟩
      exact .cons (edit_iff.mp step) (ih.mp more)
    · intro h
      cases h with
      | cons step more => exact ⟨_,edit_iff.mpr step,ih.mpr more⟩

theorem init_iff :
    e.initialize k value = some f ∧ f.assign (.script strict) k value = none ↔
      Initialized strict e k value f := by
  constructor
  · rintro ⟨init,immutable⟩
    cases slot : TopLevel.find k e.locals with
    | none => rw [Env.initialize,slot] at init; cases init
    | some cell =>
      rcases cell with ⟨_ | old, (_ | _)⟩ <;> rw [Env.initialize,slot] at init
      · have pending : Pending e [k] := by
          intro x mem
          cases mem with
          | head => exact slot
          | tail _ bad => cases bad
        obtain ⟨_,written,_⟩ := TopLevel.Constants.start strict value (by simp) pending
        have same := written.init
        rw [Env.initialize,slot] at same
        cases same
        cases init
        exact written
      · cases init
        rw [TopLevel.assign_head] at immutable
        cases immutable
      · cases init
      · cases init
  · exact fun h => ⟨h.init,h.immutable _⟩

def setConst (strict : Bool) (k : Key) (value : V) : Code Env Unit :=
  seq (edit fun env => env.initialize k value) <|
    .read fun env => ensure (env.assign (.script strict) k value).isNone

theorem initialized_iff :
    Trace (setConst strict k value) e () f ↔ Initialized strict e k value f := by
  rw [setConst,seq_iff,← init_iff]
  constructor
  · rintro ⟨_,step,check⟩
    rw [trace_iff,Flow.Runs.read_iff,← trace_iff,ensure_iff,Option.isNone_iff_eq_none] at check
    obtain ⟨immutable,rfl⟩ := check
    exact ⟨edit_iff.mp step,immutable⟩
  · rintro ⟨h,unchanged⟩
    refine ⟨_,edit_iff.mpr h,?_⟩
    rw [trace_iff,Flow.Runs.read_iff,← trace_iff,ensure_iff,Option.isNone_iff_eq_none]
    exact ⟨unchanged,rfl⟩

end JsProof.Test262.TemporalAccessorComposition
