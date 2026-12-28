import Test262IteratorBuildObserve

/-!
Normal completion of Array.from and all later assertions.
Keep the heap before destructive descriptor probes. Reject missing
operations, unsupported callbacks and exhausted evaluator fuel.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorBuild
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)

open IteratorCopy.Read (endAssertion)

def Program.build (p : Program) :=
  ArrayFrom.run p.context (ops p) 160 (initial p) .start

def Program.run (p : Program) : Option Memory := do
  let out ← p.build
  let .normal (.object i) := out.status | none
  guard (decide (out.phase = .complete) && !out.heap.extra.unsupported)
  observe out.heap i p

structure Built (p : Program) (i : ObjectId) (h : Memory) : Prop where
  steps : ArrayFrom.Runs p.context (ops p) (initial p) .start ⟨.complete,.normal (.object i),h⟩
  supported : h.extra.unsupported = false

def Complete (z : Memory) (p : Program) : Prop :=
  ∃ i h, p.build = some ⟨.complete,.normal (.object i),h⟩ ∧ Built p i h ∧ observe h i p = some z

theorem Built.unique {p i h j u} (x : Built p i h) (y : Built p j u) :
    i = j ∧ h = u := by
  cases x.steps.unique y.steps
  exact ⟨rfl,rfl⟩

def Program.accept (helpers : Bool) (p : Program) :=
  decide (p.helper = helpers) && p.run.isSome

def Program.both := Program.accept false
def Program.helpers := Program.accept true

def Passed (helpers : Bool) (p : Program) : Prop :=
  p.helper = helpers ∧ ∃ z, Complete z p

variable {helpers : Bool} {p : Program} {z : Memory}

theorem run_iff : p.run = some z ↔ Complete z p := by
  constructor
  · intro ok
    obtain ⟨⟨phase,status,h⟩,ran,rest⟩ := unpack ok
    cases status with
    | normal v =>
      cases v with
      | object i =>
        obtain ⟨_,safe,hit⟩ := unpack rest
        have ready : (decide (phase = .complete) && !h.extra.unsupported) = true := guarded safe
        rw [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ready
        obtain ⟨rfl,support⟩ := ready
        exact ⟨i,h,ran,⟨ArrayFrom.sound ran,support⟩,hit⟩
      | _ => cases rest
    | _ => cases rest
  · rintro ⟨i,h,ran,ok,hit⟩
    refine repack ran ?_
    change (do
      guard (decide (ArrayFrom.Phase.complete = .complete) && !h.extra.unsupported)
      observe h i p) = some z
    rw [ok.supported]
    exact hit

theorem Complete.unique {w} (one : Complete z p) (two : Complete w p) : z = w :=
  Option.some.inj ((run_iff.mpr one).symm.trans (run_iff.mpr two))

theorem accept_iff : p.accept helpers = true ↔ Passed helpers p := by
  rw [Program.accept,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨helper,ok⟩
    cases ran : p.run with
    | none => rw [ran] at ok;cases ok
    | some t => exact ⟨helper,t,run_iff.mp ran⟩
  · rintro ⟨helper,t,done⟩
    exact ⟨helper,by rw [run_iff.mpr done];rfl⟩

def Pass (helpers strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helpers p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.accept helpers = true) (mode : Bool) : Pass helpers mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,accept_iff.mp checked⟩
end JsProof.Test262.IteratorBuild
