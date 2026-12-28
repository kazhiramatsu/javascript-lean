import Test262AsyncIteratorTwinJobs

/-!
An accepted run recovers both observed promises, their direct and
inherited prototype checks, the two different outcomes and the single
host report. No floating unhandled rejection remains.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorTwin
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
open AsyncIteratorCopy (Item Cell Entries request asyncKey)
open AsyncFromSync (Payload)
open IteratorCells.Id (mapFn control next)
open Assignments (ascii)
open AsyncIteratorCopy (Ready)
open AsyncIteratorReject.Assertion (Constructor Case allocate waitOn attach unit)
open AsyncIteratorClose (leaving leaveRequest)
open Assignment.Closing (returnKey)

def Program.run (p : Program) : Option World := do
  let s ← p.start
  let t ← engine.run s 128
  guard (valid p t)
  return t

def Program.both (p : Program) := p.run.isSome

def Passed (p : Program) (t : World) : Prop :=
  ∃ s jobs, p.start = some s ∧ Reactions.Runs engine s jobs t ∧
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
    have run : engine.run s 128 = some z := by
      obtain ⟨extra,e⟩ := Nat.exists_eq_add_of_le bound
      rw [e];exact ran.replay extra
    refine repack made (repack run (repack (x:=()) ?_ rfl))
    rw [ok];rfl




theorem completion (ok : Passed p z) :
    z.tasks.queue = [] ∧ z.tasks.unhandled = [] ∧ z.extra.reports = [[]] ∧
      z.extra.approvals = [.testError] ∧ outcome z 0 = some unit ∧
      (pool z).closing = true ∧ (pool z).resumed = true ∧ pair p z = true := by
  obtain ⟨_,_,_,ran,_,checked⟩ := ok
  unfold valid AsyncIteratorReject.Assertion.complete at checked
  repeat rw [Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨⟨⟨⟨_,empty⟩,reports⟩,approvals⟩,subject⟩,closing⟩,resumed⟩,pair⟩ := checked
  have quiet : z.tasks.unhandled = [] := by
    cases e : z.tasks.unhandled with
    | nil => rfl
    | cons => rw [e] at empty;cases empty
  exact ⟨ran.empty,quiet,of_decide_eq_true reports,of_decide_eq_true approvals,
    of_decide_eq_true subject,closing,resumed,pair⟩

private theorem someUnit {x : Option Unit} (yes : x.isSome = true) : x = some () := by
  cases x with
  | none => cases yes
  | some u => cases u;rfl

theorem both_observed (ok : Passed p z) :
    ∃ l r, (pool z).first = some l ∧ (pool z).second = some r ∧
      l.dst ≠ r.dst ∧ l.id ≠ r.id ∧ l.waiting = none ∧ r.waiting = none ∧
      (pool z).binding = some r.id ∧ (pool z).observations = [l.id,r.id] ∧
      examine (pool z).heap (.object l.id) = some () ∧
      examine (pool z).heap (.object r.id) = some () ∧
      arrived p z l = true ∧ failed p z r = true := by
  have accepted := (completion ok).2.2.2.2.2.2.2
  dsimp only [pair] at accepted
  cases h : (pool z).first with
  | none => rw [h] at accepted;cases accepted
  | some l =>
   cases j : (pool z).second with
   | none => rw [h,j] at accepted;cases accepted
   | some r =>
    rw [h,j] at accepted
    repeat rw [Bool.and_eq_true] at accepted
    obtain ⟨⟨⟨⟨⟨unique,names⟩,left⟩,right⟩,first⟩,second⟩ := accepted
    obtain ⟨dst,id,f,g⟩ := of_decide_eq_true unique
    obtain ⟨binding,seen⟩ := of_decide_eq_true names
    exact ⟨l,r,rfl,rfl,dst,id,f,g,binding,seen,someUnit left,someUnit right,first,second⟩

theorem results (ok : Passed p z) :
    ∃ l r i x xs, (pool z).first = some l ∧ (pool z).second = some r ∧
      p.second = x::xs ∧ r.ready.heap.extra.error = some i ∧
      outcome z l.dst = some (delivered .first) ∧
      outcome z r.dst = some (.rejected (.testError i)) ∧
      (pool z).calls = [[ArrayFrom.index x,ArrayFrom.index 0]] := by
  obtain ⟨l,r,h,j,_,_,_,_,_,_,_,_,first,second⟩ := both_observed ok
  unfold arrived at first
  cases ha : l.ready.heap.node l.ready.target with
  | none => rw [ha] at first;cases first
  | some o =>
   rw [ha] at first
   unfold failed at second
   cases value : p.second with
   | nil => rw [value] at second;cases second
   | cons x xs =>
    cases error : r.ready.heap.extra.error with
    | none => rw [value,error] at second;cases second
    | some i =>
     rw [value,error] at second
     have delivered := (Bool.and_eq_true_iff.mp first).2
     obtain ⟨args,out⟩ := Bool.and_eq_true_iff.mp second
     exact ⟨l,r,i,x,xs,h,j,rfl,error,of_decide_eq_true delivered,of_decide_eq_true out,
      of_decide_eq_true args⟩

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
end JsProof.Test262.AsyncIteratorTwin
