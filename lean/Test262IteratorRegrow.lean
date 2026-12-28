import Test262IteratorRegrowRun

/-!
Each constructor iteration starts with an independent buffer and
four simultaneously valid views. Every assertion and each standalone
iterator creation is checked. Later changes preserve view identity,
including periods where the original extent no longer fits.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorRegrow
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (Bytes zeros)
open Resizable (Block)
open IteratorResize (Buffer Image Fill written extent Region Site Name Row Final
  Trace Plan HeapState layout owner method iterator heap)


def names : List Name := [.fixed,.offset,.tracking,.trackingOffset]

def observes : Command → Bool
  | .compare .. | .raise .. => true
  | _ => false

def Program.enabled (p : Program) : Bool :=
  decide (p.initial ≤ 6) && (names.all (fun x => decide ((p.views.get x).endPos ≤ p.initial)) &&
    p.commands.any observes)

def Program.run (p : Program) : Option Buffer :=
  if p.enabled then execute p p.commands (written p.initial) else none

def Program.both (p : Program) := p.run.isSome

structure Iteration (p : Program) (z : Buffer) (le : Bool) (e : Element) : Prop where
  prepared : ∀ x, ((p.views.get x).view e).offset % e.bytes = 0 ∧
    ((p.views.get x).view e).Fits (p.initial*e.bytes)
  writer : ∀ n, (Region.view ⟨0,none⟩ e).Fits (n*e.bytes)
  fresh : ∃ mem, Fill e le p.initial p.initial zeros mem
  body : ∀ mem, Fill e le p.initial p.initial zeros mem →
    ∃ last, Steps p e le p.commands (written p.initial) (extent e p.initial mem) z last ∧
      Image e le z last

structure Passed (p : Program) (z : Buffer) : Prop where
  enabled : p.enabled = true
  success : execute p p.commands (written p.initial) = some z
  helper : ∀ le enabled, TypedArrayFamily.Visits (Iteration p z le)
    (ForOf.Resize.constructors enabled)

variable {p : Program} {z h : Buffer}

theorem listed (x : Name) : x ∈ names := by
  cases x
  · exact .head _
  · exact .tail _ (.head _)
  · exact .tail _ (.tail _ (.head _))
  · exact .tail _ (.tail _ (.tail _ (.head _)))

theorem run_iff : p.run = some z ↔ Passed p z := by
  rw [Program.run]
  constructor
  · intro ok
    split at ok
    next valid =>
      refine ⟨valid,ok,?_⟩
      rw [Program.enabled,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
        Values.checked_all] at valid
      intro le enabled
      apply TypedArrayFamily.visits_iff.mpr
      intro e _
      refine ⟨fun x => IteratorResize.construct
        (of_decide_eq_true (valid.2.1 x (listed x))) e,
        fun n => (IteratorResize.construct (r:=⟨0,none⟩) (Nat.zero_le n) e).2,
        IteratorResize.fill e le valid.1 (Nat.le_refl _) zeros,?_⟩
      intro mem writes
      exact steps (writes.image valid.1) ok
    · cases ok
  · intro verified
    rw [ite_eq_left verified.enabled]
    exact verified.success

theorem check_iff : p.both = true ↔ ∃ z, Passed p z := by
  rw [Program.both]
  constructor
  · intro ok
    cases hit : p.run with
    | none => rw [hit] at ok;cases ok
    | some z => exact ⟨_,run_iff.mp hit⟩
  · rintro ⟨_,done⟩
    rw [run_iff.mpr done];rfl

theorem Passed.unique (a : Passed p h) (b : Passed p z) : h = z :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p z, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p z

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) := by
  obtain ⟨z,ran⟩ := check_iff.mp checked
  exact ⟨ts,p,z,lexedWith lexAll bind comment lex mode,read,ran⟩
end JsProof.Test262.IteratorRegrow
