import Test262IteratorConcatArraysEffects

/-!
Source order evidence for dense-array operands, acquisition counts
and delayed opening. The finite loop evaluator also certifies an
execution without the evaluator's budget in Visited.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorConcatArrays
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
open IteratorBox.Driver (core byRequest property)
open Iteration.Helper (phase)
open IteratorTrace (helperProto)
open IteratorPlan (Binding)
open IteratorFrom (ObjectResult)
open IteratorTrace (reserve)
open IteratorConcat (Session installed begin ask)
open IteratorInner.ValuesPath (atNat beginAt actions)
open IteratorTrace (arrayProto arrayObject valuesFn)

def Program.run : Program → Option Memory
  | .loop p => check p
  | .counts p => counted p
  | .order p => ordered p
  | .done n k v => IteratorConcatArrays.done n k v

def Complete (z : Memory) : Program → Prop
  | .loop p => ∃ s i h, setup p.source = some (s,i,h) ∧ loop i p 33 0 s h = some z ∧
      Visited i p 0 s h z
  | .counts p => counted p = some z
  | .order p => ordered p = some z
  | .done n copies v =>
    ∃ a i h s t, empty n = (a,i,h) ∧ begin a h (List.replicate copies i) = some (s,t) ∧
      arrayFrom a s t = some z ∧ localValue z "valueAccesses" = some (.primitive v)

def Program.accept (helpers : Bool) (p : Program) :=
  decide (p.helper = helpers) && p.run.isSome

def Program.both := Program.accept false
def Program.helpers := Program.accept true

def Passed (helpers : Bool) (p : Program) : Prop :=
  p.helper = helpers ∧ ∃ z, Complete z p

variable {helpers : Bool} {p : Program} {z : Memory}

theorem run_iff : p.run = some z ↔ Complete z p := by
  cases p with
  | loop spec =>
    constructor
    · intro ok
      obtain ⟨⟨s,i,h⟩,ready,ran⟩ := unpack ok
      exact ⟨_,_,_,ready,ran,visited ran⟩
    · rintro ⟨_,_,_,ready,ran,_⟩
      exact repack ready ran
  | done n copies v =>
    refine ⟨observed_accesses,?_⟩
    rintro ⟨a,i,h,s,t,setup,ran,ended,matched⟩
    change done n copies v = _
    unfold done
    rw [setup]
    refine repack ran (repack ended ?_)
    rw [decide_eq_true matched]
    rfl
  | _ => rfl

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
end JsProof.Test262.IteratorConcatArrays
