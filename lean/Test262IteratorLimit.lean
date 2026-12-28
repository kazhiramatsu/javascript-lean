import Test262IteratorLimitChecks

/-!
Every consumer in source order, including the replacement of the
log between class trials. Normal completion requires all observations
on the result and on the side effects to match.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorLimit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum number)
open IteratorPlan (Method staticRead hidden iterProto iterCtor)
open IteratorTrace (Memory Response Cell data root setLocal localValue stuck)
open Iteration (Record)
open Iteration.Helper (Request)
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey valueKey doneKey)
open IteratorStream (completed complete_ok Source iteratorKey)
open IteratorFrom (func cfg)
open IteratorBox.Driver (Actions)
open IteratorTrace (save sequence result)
open IteratorInner (extend mapActions)
open IteratorTrace (bump)
open IteratorInner (remember privateKey)
open IteratorBox.Driver (core driver)

def execute {α} (f : Memory → α → Option Memory) : Memory → List α → Option Memory
  | h,[] => some h
  | h,x::xs => do execute f (← f h x) xs

inductive Steps {α} (f : Memory → α → Option Memory) : Memory → List α → Memory → Prop
  | nil : Steps f h [] h
  | next : f h x = some t → Steps f t xs z → Steps f h (x::xs) z

theorem steps_iff {α} {f : Memory → α → Option Memory} {h xs z} :
    execute f h xs = some z ↔ Steps f h xs z := by
  constructor
  · intro ok
    induction xs generalizing h with
    | nil => cases ok;exact .nil
    | cons _ _ ih =>
      obtain ⟨_,ran,rest⟩ := unpack ok
      exact .next ran (ih rest)
  · intro ok
    induction ok with
    | nil => rfl
    | next ran _ rest => exact repack ran rest

def Program.run : Program → Option Memory
  | .drop src ds => execute (blocks src) initial ds
  | .take src ts => execute (arrays src) initial ts
  | .watch n a b => do
    let (cls,fn,t) ← declare (newLog initial)
    let u ← trial cls fn n t a
    trial cls fn n (newLog u) b

def Complete (z : Memory) : Program → Prop
  | .drop src ds => Steps (blocks src) initial ds z
  | .take src ts => Steps (arrays src) initial ts z
  | .watch n a b => ∃ cls fn t u, declare (newLog initial) = some (cls,fn,t) ∧
      Trial cls fn n t a u ∧ Trial cls fn n (newLog u) b z

def Program.accept (helpers : Bool) (p : Program) :=
  decide (p.helper = helpers) && p.run.isSome

def Program.both := Program.accept false
def Program.helpers := Program.accept true

def Passed (helpers : Bool) (p : Program) : Prop :=
  p.helper = helpers ∧ ∃ z, Complete z p

variable {helpers : Bool} {p : Program} {z : Memory}

theorem run_iff : p.run = some z ↔ Complete z p := by
  cases p with
  | drop | take => exact steps_iff
  | watch n a b =>
    constructor
    · intro ok
      obtain ⟨⟨cls,fn,t⟩,made,rest⟩ := unpack ok
      obtain ⟨u,ran,rest⟩ := unpack rest
      exact ⟨_,_,_,_,made,trial_iff.mp ran,trial_iff.mp rest⟩
    · rintro ⟨_,_,_,_,made,ran,last⟩
      exact repack made (repack (trial_iff.mpr ran) (trial_iff.mpr last))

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
end JsProof.Test262.IteratorLimit
