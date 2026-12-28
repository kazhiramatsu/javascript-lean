import Test262ArrayOfOutcomes
import ObjectArrayOfWrites

/-!
Evaluate each call, perform all of its source observations and
continue in the resulting state. Calls share constructor counters and
the ordinary Script realm. The helper and no-helper profiles are disjoint.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayOf
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open IteratorBuild.Read (small expected equal instanceOf)
open IteratorCopy.Read (endAssertion endObject define)
open Assign (lengthKey indexKey)
open ArrayOf (Site Ops End)
open Assignment.Closing (Hooks)
open IteratorBuild (plain customInstance constructor inherited)
open IteratorBuild.Id (root arrayProto customProto objectCtor arrayCtor ctor)
open Compound.ArithmeticNumber (sum)


def Trial.values (p : Trial) := p.args.map Value.primitive

def Trial.run (p : Trial) (h : Memory) : Option Memory := do
  let t ← p.prepare h
  let out ← Iteration.ArrayOf.run (ops p.builder) t p.builder.ctor p.values
  responds p.builder p.check out

def runAll : List Trial → Memory → Option Memory
  | [],h => some h
  | p::ps,h => do runAll ps (← p.run h)

def Program.run (p : Program) := runAll p.calls initial

def verify (helper : Bool) (p : Program) :=
  decide (p.helper = helper) && p.run.isSome

def Checked (p : Trial) (h z : Memory) : Prop :=
  ∃ t out, p.prepare h = some t ∧
    Iteration.ArrayOf.Executes (ops p.builder) t p.builder.ctor p.values out ∧
    Answer p.builder p.check out z

inductive Ran : List Trial → Memory → Memory → Prop where
  | nil : Ran [] h h
  | cons : Checked p h t → Ran ps t z → Ran (p::ps) h z

def Passed (helper : Bool) (p : Program) : Prop :=
  p.helper = helper ∧ ∃ z, Ran p.calls initial z

variable {p : Trial} {h t z : Memory} {ps : List Trial}

theorem trial_iff : p.run h = some z ↔ Checked p h z := by
  constructor
  · intro ok
    obtain ⟨t,prepared,ok⟩ := unpack ok
    obtain ⟨out,ran,done⟩ := unpack ok
    exact ⟨t,out,prepared,Iteration.ArrayOf.run_iff.mp ran,answer_iff.mp done⟩
  · rintro ⟨t,out,prepared,ran,done⟩
    exact repack prepared (repack (Iteration.ArrayOf.run_iff.mpr ran) (answer_iff.mpr done))

theorem no_inherited_setter {i k xs b} (ordinary : b ≠ Builder.throwIndex)
    (done : Iteration.ArrayOf.Defined (ops b) i h k xs z) :
    z.extra = h.extra ∧ ∀ j, j ≠ i → z.node j = h.node j := by
  induction done with
  | done => exact ⟨rfl,fun _ _ => rfl⟩
  | @step h k x t xs u first _ ih =>
    have frame : t.extra = h.extra ∧ ∀ j, j ≠ i → t.node j = h.node j := by
      dsimp only [ops] at first
      cases arr : b.isArray with
      | true =>
        rw [arr,ite_eq_left rfl] at first
        obtain ⟨same,others,_⟩ := Iteration.ArrayOf.installed first
        exact ⟨same,others⟩
      | false =>
        rw [arr,ite_eq_right Bool.false_ne_true,ite_eq_right ordinary] at first
        obtain ⟨same,others,_⟩ := Iteration.ArrayOf.ordinary_frame first
        exact ⟨same,others⟩
    exact ⟨ih.1.trans frame.1,fun j ne => (ih.2 j ne).trans (frame.2 j ne)⟩

theorem normal {observations} (kind : p.check = .values observations)
    (ok : Checked p h z) :
    ∃ start i site u w,
      p.prepare h = some start ∧
      Iteration.ArrayOf.Started (ops p.builder) start p.builder.ctor p.values.length site (.normal i,u) ∧
      Iteration.ArrayOf.Defined (ops p.builder) i u 0 p.values w ∧
      (ops p.builder).finish w i p.values.length = some (.normal (),z) ∧
      ∀ q ∈ observations, observed z p.builder i q = true := by
  obtain ⟨start,out,prepared,ran,ans⟩ := ok
  rw [kind] at ans
  cases ans with
  | success _ _ check =>
    obtain ⟨rfl,seen⟩ := all_observed check
    obtain ⟨_,i,site,u,w,eq,built,writes,last⟩ := ran.returns rfl
    cases eq
    exact ⟨start,_,site,u,w,prepared,built,writes,last,seen⟩

theorem run_iff : runAll ps h = some z ↔ Ran ps h z := by
  induction ps generalizing h with
  | nil =>
    constructor
    · intro ok;cases ok;exact .nil
    · intro done;cases done;rfl
  | cons p ps ih =>
    constructor
    · intro ok
      obtain ⟨t,hit,rest⟩ := unpack ok
      exact .cons (trial_iff.mp hit) (ih.mp rest)
    · intro all
      cases all with
      | cons hit rest => exact repack (trial_iff.mpr hit) (ih.mpr rest)

theorem Ran.unique (first : Ran ps h t) (second : Ran ps h z) : t = z :=
  Option.some.inj ((run_iff.mpr first).symm.trans (run_iff.mpr second))

variable {pr : Program} {helper : Bool}

theorem verify_iff : verify helper pr = true ↔ Passed helper pr := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨mode,ok⟩
    cases run : pr.run with
    | none => rw [run] at ok;cases ok
    | some z => exact ⟨mode,z,run_iff.mp run⟩
  · rintro ⟨mode,z,done⟩
    refine ⟨mode,?_⟩
    rw [Program.run,run_iff.mpr done];rfl

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helper p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify helper p = true) (mode : Bool) : Pass helper mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verify_iff.mp checked⟩
end JsProof.Test262.ArrayOf
