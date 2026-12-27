import Test262TypedArrayUpdateStable

/-! Quantify over all enabled constructor and mutable factory visits,
all ordinary heap extensions and either byte order. The optional
immutable-buffer factory is outside ECMA-262 (2025). A call with no
explicit exclusion requires that this extension is absent. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayUpdate
open Objects TypedArrays
open TypedArrayFamily (Factory Family Features Visits)
open TypedArrayWrite (fromView fromHeap)

structure Program where
  family : Family
  cells : List Values.Datum
  exclude : Bool
  setters : List Key
  ops : List Op
  deriving Repr, Lean.ToExpr

def Program.sample (p : Program) : TypedArrayIndex.Sample := ⟨p.family,true,false,false,p.cells⟩

def Program.options (p : Program) (flags : Features) :=
  if p.exclude then TypedArraySetup.factories .mutable flags else flags.factories

def Program.supported (p : Program) (flags : Features) :=
  p.exclude = true ∨ flags.immutable = false

theorem Program.factories (p : Program) {flags : Features} (supported : p.supported flags) :
    p.options flags = p.sample.options flags := by
  rcases supported with excluded | ordinary
  · rw [options,ite_eq_left excluded];rfl
  · obtain ⟨iterable,resizable,immutable⟩ := flags
    cases ordinary
    rw [options]
    cases p.exclude <;> cases iterable <;> cases resizable <;> rfl

def Program.initial (p : Program) := Frame.mk (image p.sample) none

def check (p : Program) := decide (p.family ≠ .all) && p.sample.check &&
  (seed {} p.setters).isSome && (run p.ops p.initial).isSome

def Visit (p : Program) (f : Factory) (little : Bool) (k : Element) :=
  ∃ mem, TypedArrayIndex.Prepared p.sample k f little mem ∧
    let a := p.sample.snapshot k f little mem
    ∀ (S : Type) (h : Heap S), ∃ t saved,
      Trace (fromView a) (fromHeap a h) none p.ops t saved ∧
      Preserves (fromView a) (fromHeap a h) t

structure Verified (p : Program) : Prop where
  initialized : ∃ o, Installed {} p.setters o
  runs : ∀ (flags : Features), p.supported flags → ∀ (half little : Bool) (f : Factory),
    f ∈ p.options flags → Visits (Visit p f little) (p.family.elements half)

theorem present {α : Type} {option : Option α} (ok : option.isSome = true) :
    ∃ x, option = some x := by
  cases option with
  | none => cases ok
  | some => exact ⟨_,rfl⟩

theorem verified (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨simple,ready⟩,setup⟩,executed⟩ := ok
  obtain ⟨o,prologue⟩ := present setup
  obtain ⟨result,runOk⟩ := present executed
  refine ⟨⟨o,seed_iff.mp prologue⟩,?_⟩
  intro flags supported half little f use
  rw [p.factories supported] at use
  apply TypedArrayFamily.visits_iff.mpr
  intro k member
  have allowed := ((p.family.admitted k half).mp member).1
  obtain ⟨mem,built⟩ := TypedArrayIndex.prepared ready member use little
  refine ⟨mem,built,?_⟩
  intro a S h
  have mirror := prepared built simple allowed h
  obtain ⟨t,effect,_⟩ := trace (r := p.initial) mirror runOk
  exact ⟨t,result.saved,effect,effect.preserves⟩

end JsProof.Test262.TypedArrayUpdate
