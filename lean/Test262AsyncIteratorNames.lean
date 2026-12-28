import Test262AsyncIteratorNamesJobs

/-!
A successful derivation has exactly one mapping and one thenable
call per input element, in source order. Event messages and the
resulting dense array are also compared against the parsed script.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorNames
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
open AsyncIteratorObserve (checkArray ArrayContents confirmed orFail fieldLabel logId freshLog)
open AsyncIteratorMap (scalar multiply)
open AsyncIteratorReject.Assertion (allocate waitOn attach unit)
open Assignments (ascii)

open AsyncIteratorMap (delivered)
def series : Nat → Nat → List Nat
  | _,0 => []
  | k,n+1 => k :: series (k+1) n

theorem at_index {i n : Nat} (smaller : i < n) (k : Nat) :
    ((series k n).drop i).head? = some (k+i) := by
  induction n generalizing k i with
  | zero => exact False.elim (Nat.not_lt_zero _ smaller)
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [series,List.drop_succ_cons,ih (Nat.lt_of_succ_lt_succ smaller),Nat.add_right_comm];rfl

theorem once (k n : Nat) : (series k n).Nodup := by
  have lower : ∀ a b j, j ∈ series a b → a ≤ j := by
    intro a b j
    induction b generalizing a with
    | zero => intro h;cases h
    | succ b ih =>
      intro h
      rw [series] at h
      cases h with
      | head => exact Nat.le_refl _
      | tail _ ht => exact Nat.le_trans (Nat.le_succ _) (ih _ ht)
  induction n generalizing k with
  | zero => exact .nil
  | succ n ih =>
    rw [series,List.nodup_cons]
    exact ⟨fun h => (Nat.lt_irrefl k) (lower (k+1) n k h),ih _⟩

def observed (p : Program) (s : World) : Bool :=
  check p s && decide ((state s).requests = series 0 p.values.length) &&
    decide ((state s).completions = (state s).requests)

def valid (p : Program) (s : World) : Bool :=
  s.active.isNone && s.tasks.unhandled.isEmpty && !(state s).ready.heap.extra.bad &&
    decide (s.extra.reports = [[]]) && (state s).compared &&
    decide (outcome s 0 = some unit) && decide (outcome s 1 = some delivered) &&
    observed p s

def Program.run (p : Program) : Option World := do
  let s ← p.start
  let t ← (p.engine s).run s 128
  guard (valid p t)
  return t

def Program.both (p : Program) := p.run.isSome

def Passed (p : Program) (t : World) : Prop :=
  ∃ s jobs, p.start = some s ∧ Reactions.Runs (p.engine s) s jobs t ∧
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
    have run : (p.engine s).run s 128 = some z := by
      obtain ⟨extra,e⟩ := Nat.exists_eq_add_of_le bound
      rw [e];exact ran.replay extra
    refine repack made (repack run (repack (x:=()) ?_ rfl))
    rw [ok];rfl



theorem completion (ok : Passed p z) :
    z.tasks.queue = [] ∧ z.tasks.unhandled = [] ∧ z.extra.reports = [[]] ∧
    outcome z 0 = some unit ∧ outcome z 1 = some delivered ∧
    (state z).compared = true ∧ observed p z = true := by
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

theorem indices (ok : Passed p z) :
    (state z).requests = series 0 p.values.length ∧ (state z).completions = (state z).requests := by
  obtain ⟨_,_,_,_,_,_,recorded⟩ := completion ok
  unfold observed at recorded
  repeat rw [Bool.and_eq_true] at recorded
  exact ⟨of_decide_eq_true recorded.1.2,of_decide_eq_true recorded.2⟩

theorem exact_calls (ok : Passed p z) :
    (state z).completions.Nodup ∧
    ∀ i, i < p.values.length → ((state z).completions.drop i).head? = some i := by
  obtain ⟨requests,calls⟩ := indices ok
  rw [calls,requests]
  refine ⟨once _ _,?_⟩
  intro i lt
  rw [at_index lt,Nat.zero_add]

theorem observed_arrays (ok : Passed p z) :
    let r := (state z).ready
    ArrayContents r.heap r.target p.result ∧ ArrayContents r.heap logId (p.calls.map Datum.text) := by
  obtain ⟨_,_,_,_,_,_,recorded⟩ := completion ok
  unfold observed check at recorded
  repeat rw [Bool.and_eq_true] at recorded
  exact ⟨confirmed recorded.1.1.1,confirmed recorded.1.1.2⟩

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
end JsProof.Test262.AsyncIteratorNames
