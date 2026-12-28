import Test262IteratorCellsRun

/-!
A throw counts only at the mapper step and with the fresh
Test262Error identity recorded by the callback. Ordinary completion
requires every read, optional second call and mapping step.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorCells
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)

open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (small equal expected instanceOf)
open IteratorCopy.Read (endObject)
open IteratorMap.Read (copy aliasName)

def Program.post : Program → Option (Nat × Datum × Elements)
  | .missing n _ v ys => some (n,v,ys)
  | _ => none

def Program.throws : Program → Bool
  | .failed _ => true
  | _ => false

def error (out : End) : Bool :=
  match out.heap.extra.error with
  | none => false
  | some i => decide (out.phase = .map ∧ out.status = .throwValue (.object i) ∧
      out.heap.node i = some {prototype:=some Id.errorProto})

def finish (p : Program) (out : End) : Option Memory := do
  guard (!out.heap.extra.bad)
  if p.throws then
    guard (error out)
    return out.heap
  else
    let .normal (.object id) := out.status | none
    guard (decide (out.phase = .complete) && normalize out.heap id p)
    match p.post with
    | none => return out.heap
    | some (n,v,ys) => repeatMap out.heap n v ys

def Finished (p : Program) (out : End) (t : Memory) : Prop :=
  out.heap.extra.bad = false ∧
  if p.throws then
    t = out.heap ∧ ∃ i, out.heap.extra.error = some i ∧ out.phase = .map ∧
      out.status = .throwValue (.object i) ∧ out.heap.node i = some {prototype:=some Id.errorProto}
  else
    ∃ i, out.status = .normal (.object i) ∧ out.phase = .complete ∧
      normalize out.heap i p = true ∧
      match p.post with
      | none => t = out.heap
      | some (n,v,ys) => Repeated out.heap n v ys t

def Program.run (p : Program) : Option Memory := do
  let h ← prepare p
  finish p (← p.copy h)

def Complete (z : Memory) (p : Program) : Prop :=
  ∃ h out, prepare p = some h ∧ p.copy h = some out ∧ Copied p h out ∧
    finish p out = some z ∧ Finished p out z

theorem finished {p out t} (ok : finish p out = some t) : Finished p out t := by
  obtain ⟨_,safe,rest⟩ := unpack ok
  have valid : (!out.heap.extra.bad) = true := guarded safe
  rw [Bool.not_eq_true'] at valid
  refine ⟨valid,?_⟩
  split at rest
  next yes =>
    rw [ite_eq_left yes]
    obtain ⟨_,hit,done⟩ := unpack rest
    cases done
    refine ⟨rfl,?_⟩
    have raised := guarded hit
    unfold error at raised
    cases actual : out.heap.extra.error with
    | none => rw [actual] at raised;cases raised
    | some i => rw [actual] at raised;exact ⟨i,rfl,of_decide_eq_true raised⟩
  next no =>
    rw [ite_eq_right no]
    cases status : out.status with
    | normal val =>
      cases val with
      | object i =>
        rw [status] at rest
        obtain ⟨_,hit,done⟩ := unpack rest
        have solved : (decide (out.phase = .complete) && normalize out.heap i p) = true :=
          guarded hit
        rw [Bool.and_eq_true,decide_eq_true_eq] at solved
        refine ⟨i,rfl,solved.1,solved.2,?_⟩
        cases post : p.post with
        | none => rw [post] at done;cases done;rfl
        | some triple =>
          obtain ⟨n,v,ys⟩ := triple
          rw [post] at done;exact repeated done
      | _ => rw [status] at rest;cases rest
    | _ => rw [status] at rest;cases rest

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
    obtain ⟨_,ready,rest⟩ := unpack ok
    obtain ⟨_,build,run⟩ := unpack rest
    exact ⟨_,_,ready,build,copied build,run,finished run⟩
  · rintro ⟨_,_,ready,build,_,run,_⟩
    exact repack ready (repack build run)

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
end JsProof.Test262.IteratorCells
