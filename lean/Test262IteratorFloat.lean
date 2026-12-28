import Test262IteratorFloatSearch

/-!
All assertions must pass in order, on the same bytes, after every
admissible initialization. The floatCtors order includes the derived
Float32Array and the optional Float16Array.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorFloat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness Fixed)
open DataViews (Bytes zeros Span Stores Update Encoding Admits)
open TypedArrayResize (format)
open TypedArrayWrite (Layout ElementWrite)
open IteratorResize (owner)
open ArraySearch (Method Query Request Trail Visits Searches)
open KeyedTable.Read (take datum Reader number)
open Assign (lengthKey indexKey)

def Program.test (p : Program) (a : Assertion) : Bool :=
  match ArraySearch.run p.ops initial a.request 8 with
  | none => false
  | some z => decide (z.result.map (ArraySearch.answer a.method) = .normal (.primitive a.expected))

def verify (p : Program) : Bool :=
  decide (p.size ≤ 8) && p.writes.all Entry.allowed && p.checks.all p.test

structure Checked (p : Program) (a : Assertion) (e : Element) (le : Bool)
    (h : Bytes) (z : Trail Unit) : Prop where
  execution : Searches p.ops initial a.request z
  traversed : Visits (p.query a) initial 0 z
  actual : ArraySearch.Snapshot (p.query a) initial (physical p e le h)
  heap : z.heap = initial
  answer : z.result.map (ArraySearch.answer a.method) = .normal (.primitive a.expected)

inductive Observed (p : Program) (e : Element) (le : Bool) (h : Bytes) :
    List Assertion → Prop where
  | done : Observed p e le h []
  | step : Checked p a e le h z → Observed p e le h rest → Observed p e le h (a::rest)

structure Completed (p : Program) (le : Bool) (e : Element) : Prop where
  ordinary : ∃ h, Effects p.size e le zeros p.writes h ∧ Standard p.size e le zeros p.writes h
  choices : ∀ h, Effects p.size e le zeros p.writes h →
    Image p.size e le p.contents h ∧ Observed p e le h p.checks

def Passed (p : Program) :=
  ∀ le enabled, TypedArrayFamily.Visits (Completed p le) (constructors enabled)

variable {p : Program} {a : Assertion} {e : Element} {le : Bool} {h : Bytes} {z : Trail Unit}

theorem observed (image : Image p.size e le p.contents h) (small : p.size ≤ 8)
    (ok : p.test a = true) : ∃ z, Checked p a e le h z := by
  rw [Program.test] at ok
  cases ran : ArraySearch.run p.ops initial a.request 8 with
  | none => rw [ran] at ok;cases ok
  | some z =>
    rw [ran] at ok
    have run := (ArraySearch.run_iff.mp ran).1
    have steps : Visits (p.query a) initial 0 z := by
      cases run with
      | typeError setup | thrown setup => rw [prepared small] at setup;cases setup
      | ready setup done => rw [prepared small] at setup;cases setup;exact done
    have actual := snapshot image small a
    exact ⟨_,run,steps,actual,steps.unchanged actual,of_decide_eq_true ok⟩

theorem Checked.hit (done : Checked p a e le h z) {k : Nat} (found : z.result = .normal (some k)) :
    k < p.size ∧ ArraySearch.equal a.method ((state p.size e le h).value k) (item a.needle) = true := by
  obtain ⟨_,_,_,_,_,inside,eq,same⟩ := done.traversed.snapshot_hit done.actual found
  rw [captured] at inside
  cases eq
  exact ⟨inside,same⟩

theorem Checked.miss (done : Checked p a e le h z) (miss : z.result = .normal none) :
    ArraySearch.Prefix (p.query a) initial 0 initial (p.query a).window.count :=
  done.traversed.snapshot_miss done.actual miss

theorem all_checked (image : Image p.size e le p.contents h) (small : p.size ≤ 8)
    {xs : List Assertion} (ok : xs.all p.test = true) : Observed p e le h xs := by
  induction xs with
  | nil => exact .done
  | cons a xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨_,step⟩ := observed image small ok.1
    exact .step step (ih ok.2)

theorem completes (ok : verify p = true) (u : e ∈ floating) (le : Bool) :
    Completed p le e := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_iff] at ok
  refine ⟨available u ok.1.2 _ _ _,?_⟩
  intro h steps
  have final := steps.image (fresh u _ _)
  exact ⟨final,all_checked final ok.1.1 ok.2⟩

theorem sound (ok : verify p = true) : Passed p := by
  intro le enabled
  exact TypedArrayFamily.visits_iff.mpr (fun _ hit => completes ok (member hit) le)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,parsed,sound checked⟩
end JsProof.Test262.IteratorFloat
