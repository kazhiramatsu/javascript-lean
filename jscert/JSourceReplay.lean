import JSourceReplayLine

/-! Companion certificate for Test262.StringExotic. It uses exactly
the parsed Program, split source and checks of pass_cut. A successful
gate gives a nonempty, ordered execution including every assertion. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total Restore

open Values
open JsProof.Test262.StringExotic
open JsProof.Test262.BoxedBrand (Receiver Family freshId State World)


open JsProof.Test262 (script LexedWith)
open JsProof.Test262.BigIntMethod (Visits)
open JsProof.Test262.DataViewNumericScan (lexCut)
abbrev StringReplay.Program := JsProof.Test262.StringExotic.Program

variable {helpers strict : Bool} {powers : List (Nat × Nat)}
  {p : StringReplay.Program} {s : E .t_state} {l : E .t_object_loc}

def StringReplay.gate (p : StringReplay.Program) : Bool :=
  !p.tests.isEmpty && StringReplay.setupGate p.setup && p.tests.all (StringReplay.lineGate p.setup)

structure StringReplay.Ran (helpers : Bool) (p : StringReplay.Program) : Prop where
  original : JsProof.Test262.StringExotic.Verified helpers p
  nonempty : p.tests ≠ []
  covered : StringReplay.gate p = true
  trace : ∃ s l, StringReplay.Frame p.setup s l ∧
    Visits (StringReplay.Step p.setup s l) p.tests

theorem StringReplay.sequence {setup : Setup} (f : StringReplay.Frame setup s l)
    {xs : List Assertion} (checks : Visits (ByteIndex.Checked setup) xs)
    (ok : xs.all (StringReplay.lineGate setup) = true) :
    Visits (StringReplay.Step setup s l) xs := by
  induction checks with
  | nil => exact .nil
  | cons head _ ih =>
    obtain ⟨h,rest⟩ := (Bool.and_eq_true ..).mp ok
    exact .cons (StringReplay.line f head h) (ih rest)

theorem StringReplay.complete_iff :
    StringReplay.Ran helpers p ↔
    JsProof.Test262.StringExotic.Verified helpers p ∧ StringReplay.gate p = true := by
  refine ⟨fun r => ⟨r.original,r.covered⟩,?_⟩
  rintro ⟨original,gate⟩
  have visit := ByteIndex.verified_iff.mpr original
  refine ⟨original,?_,gate,?_⟩
  · intro h
    have nonempty := visit.present
    rw [h] at nonempty
    contradiction
  · simp only [StringReplay.gate,Bool.and_eq_true] at gate
    obtain ⟨s,l,h⟩ := StringReplay.frame visit.createdObject visit.initialized gate.1.2
    exact ⟨s,l,h,StringReplay.sequence h visit.tested gate.2⟩

theorem StringReplay.at_index (run : StringReplay.Ran helpers p) :
    ∃ s l, StringReplay.Frame p.setup s l ∧
      ∀ (i : Nat) a, p.tests[i]? = some a → StringReplay.Step p.setup s l a := by
  obtain ⟨s,l,view,observed⟩ := run.trace
  refine ⟨s,l,view,?_⟩
  generalize h : p.tests = xs at observed ⊢
  clear h
  induction observed with
  | nil => intro i a hit; simp at hit
  | cons first _ ih =>
    intro i a hit
    cases i with
    | zero => cases hit; exact first
    | succ i => exact ih i a hit

def StringReplay.Pass (helpers : Bool) (powers : List (Nat × Nat))
    (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (lexCut a b) strict effective ts ∧
    JsProof.Test262.StringExotic.parse ts = some p ∧ operands p = powers ∧
    StringReplay.Ran helpers p

theorem StringReplay.original {effective : String}
    (r : StringReplay.Pass helpers powers strict effective) :
    JsProof.Test262.StringExotic.Pass helpers powers strict effective := by
  obtain ⟨a,b,ts,p,bound,read,uses,ran⟩ := r
  exact ⟨a,b,ts,p,bound,read,uses,ran.original⟩

theorem StringReplay.pass_cut {src header body a b : String} {ts : JsProof.Test262.Lex.Tokens}
    (bind : src = header ++ body) (comment : JsProof.Test262.headerOK header = true)
    (tokens : lexCut a b body = .ok ts)
    (parsed : JsProof.Test262.StringExotic.parse ts = some p)
    (uses : operands p = powers)
    (ok : check helpers p = true) (guarded : StringReplay.gate p = true) (mode : Bool) :
    StringReplay.Pass helpers powers mode (script mode src) :=
  ⟨a,b,ts,p,JsProof.Test262.lexedWith _ bind comment tokens mode,parsed,uses,
    StringReplay.complete_iff.mpr ⟨verified ok,guarded⟩⟩


end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringReplay.sequence
#print axioms JsProof.JSCert.Source.StringReplay.complete_iff
#print axioms JsProof.JSCert.Source.StringReplay.at_index
#print axioms JsProof.JSCert.Source.StringReplay.original
#print axioms JsProof.JSCert.Source.StringReplay.pass_cut
