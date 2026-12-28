import Test262IteratorGuardRun

/-!
An ordinary receipt uses the 2025/2026 rules. A separate edition
receipt needs both a complete run under the current draft and a witness
to the first failed assertion under the earlier rules, on the same
source bytes and interpreted program.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorGuard
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method Callback)
open Iteration.Guard (Edition Need)
open IteratorPlan (staticRead iterProto hidden)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)

def Program.outcome (p : Program) (ed : Edition) (expected : Verdict) : Bool :=
  match run ed {} p.body with
  | none => false
  | some (v,_) => decide (v = expected)

def Program.success (p : Program) (helper : Bool) : Bool :=
  decide (p.helper = helper) && p.outcome .fixed .pass

def Program.separates (p : Program) (helper : Bool) (why : Issue) : Bool :=
  decide (p.helper = helper) && p.outcome .draft .pass && p.outcome .fixed (.fails why)

def Program.both (p : Program) := p.success false
def Program.helpers (p : Program) := p.success true
def Program.draftLimit (p : Program) := p.separates false .returned
def Program.draftGetter (p : Program) := p.separates false .getter
def Program.draftEffects (p : Program) := p.separates true .returned

def Passed (p : Program) (helper : Bool) :=
  p.helper = helper ∧ ∃ z, Trace .fixed {} p.body .pass z

def Separated (p : Program) (helper : Bool) (why : Issue) :=
  p.helper = helper ∧ (∃ z, Trace .draft {} p.body .pass z) ∧
    (∃ z, Trace .fixed {} p.body (.fails why) z ∧ Witness .fixed {} p.body why z) ∧
    ¬Passed p helper

theorem outcome_iff {p : Program} {ed v} :
    p.outcome ed v = true ↔ ∃ z, Trace ed {} p.body v z := by
  rw [Program.outcome]
  constructor
  · cases observed : run ed {} p.body with
    | none => intro bad; cases bad
    | some pair =>
      obtain ⟨tag,z⟩ := pair
      intro ok
      have eq : tag = v := of_decide_eq_true ok
      cases eq
      exact ⟨z,Trace.run_iff.mp observed⟩
  · rintro ⟨z,ran⟩
    rw [Trace.run_iff.mpr ran]
    exact decide_eq_true rfl

theorem check_iff {p : Program} {helper : Bool} : p.success helper = true ↔ Passed p helper := by
  rw [Program.success,Bool.and_eq_true,decide_eq_true_eq,outcome_iff]
  rfl

theorem separates_iff {p : Program} {helper why} :
    p.separates helper why = true ↔ Separated p helper why := by
  rw [Program.separates,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,outcome_iff,outcome_iff]
  constructor
  · rintro ⟨⟨used,draft⟩,z,fixed⟩
    refine ⟨used,draft,⟨z,fixed,fixed.witness⟩,?_⟩
    rintro ⟨_,_,normal⟩
    exact fixed.exclusive normal
  · rintro ⟨used,draft,⟨z,fixed,_⟩,_⟩
    exact ⟨⟨used,draft⟩,z,fixed⟩

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p helper

def DraftPass (helper : Bool) (why : Issue) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Separated p helper why

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {helper : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.success helper = true) (mode : Bool) : Pass helper mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,check_iff.mp checked⟩

theorem draftBoth {src header body : String} {ts : Tokens} {p : Program} {helper : Bool} {why : Issue}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.separates helper why = true) (mode : Bool) :
    DraftPass helper why mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,separates_iff.mp checked⟩
end JsProof.Test262.IteratorGuard
