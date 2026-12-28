import Test262AsyncIteratorMapJobs

/-!
The async callback completes only after its actual comparison. Both
strictness modes give the same result because no admitted callback
can access this or capture a global binding modified by the harness.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorMap
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take text word datum Reader)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)
open IteratorCells (State Memory)
open IteratorCells.Id (root source iterProto arrayProto stringProto arrayIter stringIter)
open IteratorCells (plain)
open Assignment.Closing (returnKey)
open AsyncIteratorReject (Parts)
open AsyncIteratorReject.Assertion (allocate waitOn)
open AsyncFromSync (Payload)
open AsyncIteratorReject.Assertion (attach establish)
open AsyncIteratorCopy (Item request asyncKey Cell Entries)

def Program.subject (p : Program) :=
  match p.input with
  | .wrapped => 2
  | _ => 1

def valid (p : Program) (s : World) : Bool :=
  s.active.isNone && s.tasks.unhandled.isEmpty && !(state s).ready.heap.extra.bad &&
    decide (s.extra.reports = [[]]) && (state s).compared &&
    decide (result s 0 = some unit) && decide (result s p.subject = some delivered) &&
    p.check.matches s

def Program.run (p : Program) : Option World := do
  let s ← p.start
  let t ← (engine s).run s 128
  guard (valid p t)
  return t

def Program.both (p : Program) := p.run.isSome

def Passed (p : Program) (t : World) : Prop :=
  ∃ s jobs, p.start = some s ∧ Reactions.Runs (engine s) s jobs t ∧
    jobs.length ≤ 128 ∧ valid p t = true

variable {p : Program} {z h : World}

theorem run_iff : p.run = some z ↔ Passed p z := by
  constructor
  · intro ok
    obtain ⟨s,made,ok⟩ := unpack ok
    obtain ⟨t,run,ok⟩ := unpack ok
    obtain ⟨_,valid,ok⟩ := unpack ok
    cases ok
    obtain ⟨js,ran,bound⟩ := Reactions.Engine.sound run
    exact ⟨s,js,made,ran,bound,guarded valid⟩
  · rintro ⟨s,js,made,ran,bound,ok⟩
    have run : (engine s).run s 128 = some z := by
      obtain ⟨extra,e⟩ := Nat.exists_eq_add_of_le bound
      rw [e];exact ran.replay extra
    refine repack made (repack run (repack (x:=()) ?_ rfl))
    rw [ok];rfl



theorem completion (ok : Passed p z) :
    z.tasks.queue = [] ∧ z.tasks.unhandled = [] ∧ z.extra.reports = [[]] ∧
    result z 0 = some unit ∧ result z p.subject = some delivered ∧
    (state z).compared = true ∧ p.check.matches z = true := by
  obtain ⟨_,_,_,ran,_,ok⟩ := ok
  unfold valid at ok
  repeat rw [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨_,empty⟩,_⟩,reports⟩,compared⟩,main⟩,subject⟩,check⟩ := ok
  have quiet : z.tasks.unhandled = [] := by
    cases e : z.tasks.unhandled with
    | nil => rfl
    | cons => rw [e] at empty;cases empty
  exact ⟨ran.empty,quiet,of_decide_eq_true reports,of_decide_eq_true main,
    of_decide_eq_true subject,compared,check⟩

theorem Passed.count {n} (ok : Passed p z) (target : p.check = .count n) :
    (state z).count = n := by
  obtain ⟨_,_,_,_,_,_,seen⟩ := completion ok
  rw [target] at seen
  exact of_decide_eq_true seen

theorem Passed.encoded (ok : Passed p z) (target : p.check = .identity) :
    ∃ o id, (state z).ready.heap.node (state z).ready.target = some o ∧
      o.own (indexKey 0) = some (.fresh (.object prom)) ∧ prom ≠ source ∧
      (state z).saved = some id ∧ result z id = some contained := by
  obtain ⟨_,_,_,_,_,_,seen⟩ := completion ok
  rw [target] at seen
  obtain ⟨o,id,node,_,slot,distinct,saved,settled⟩ := identity seen
  exact ⟨o,id,node,slot,distinct,saved,settled⟩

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

def verify (kind : Profile) (p : Program) := decide (p.profile = kind) && p.both

def Pass (kind : Profile) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p z, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.profile = kind ∧ Passed p z

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {kind : Profile}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify kind p = true) (mode : Bool) : Pass kind mode (script mode src) := by
  obtain ⟨ordered,ok⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨z,passed⟩ := check_iff.mp ok
  exact ⟨ts,p,z,lexedWith lexAll bind comment lex mode,read,of_decide_eq_true ordered,passed⟩
end JsProof.Test262.AsyncIteratorMap
