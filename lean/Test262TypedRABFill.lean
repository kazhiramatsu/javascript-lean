import Test262TypedRABFillEffect
import Test262TypedRABSpanEffect
import Test262IteratorFragments

/-!
ECMA-262 2025 §§21.2.1.1 and 23.2.3.9. Each helper invocation
runs against a fresh block. The two error paths have the same visible
exception and buffer state but different argument and validation order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABFill
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block Resize)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Image extent)
open IteratorStable (empty)
open IteratorSearch (Edit argument start update)
open TypedArrays.Ranges (Request Runs prepare runs_iff)
open IteratorResizeCallback (State Memory)
open IteratorFragments (Spells Chunk)

def initial (e : Element) := extent e 4 zeros

structure Run (r : Scenario) (le : Bool) (e : Element) : Prop where
  fits : (fixed.view e).offset % e.bytes = 0 ∧ (fixed.view e).Fits (4*e.bytes)
  branchSelection : ∀ derived, bigBranch e derived = some (format e).big
  lookup : TypedRange.Lookup "fill" TypedRange.filler ⟨e,0,some 4⟩ (.live (initial e).size)
  conversion : TypedRABSpan.Converted r.change
  exact : TypedRABSpan.capacity r.size e
  writes : ∃ b, Resize 0 (initial e) (r.size*e.bytes) true (true,b) ∧
    Image e le ((empty 4).after r.size) b ∧
    ∀ h, (r.ops (format e).big).check h =
      (fixed.record e (if h.extra.resized then b else initial e)).length
  result : r.Rejected (format e).big

theorem execute {r : Scenario} (ok : r.check = true) (le : Bool) (e : Element) :
    Run r le e := by
  have bound := Nat.le_trans (Nat.le_of_lt (Scenario.short ok)) (by decide : 4 ≤ 8)
  have first := IteratorStable.empty_image e le (by decide : 4 ≤ 8)
  obtain ⟨b,resize,seen⟩ := first.change bound
  refine ⟨IteratorResize.construct (by decide) _,branch e,TypedRange.fill_lookup _ _,
    IteratorSearch.valueOf _,TypedRABSpan.indexed bound _,⟨b,resize,seen,?_⟩,
    Scenario.rejected ok _⟩
  intro h
  change fixed.length (if h.extra.resized then r.size else 4) = _
  cases h.extra.resized
  · exact (IteratorResize.measured first).symm
  · exact (IteratorResize.measured seen).symm

def verify (p : Program) := !p.cases.isEmpty && p.cases.all Scenario.check
def Passed (p : Program) := p.cases ≠ [] ∧
  ∀ r ∈ p.cases, ∀ le enabled,
    TypedArrayFamily.Visits (Run r le) (ForOf.Resize.constructors enabled)

theorem sound {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.not_eq_true',Values.checked_all] at ok
  refine ⟨fun empty => ?_,fun _ mem le _ =>
    TypedArrayFamily.visits_iff.mpr (fun e _ => execute (ok.2 _ mem) le e)⟩
  rw [empty] at ok
  cases ok.1

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,parsed,sound ok⟩

namespace Staged

structure Certificate (s : String) where
  tree : Chunk read true s
  program : Program
  parsed : grouped tree.items = some program
  tested : verify program = true

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ pre source items p, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ Spells read true items source ∧
    grouped items = some p ∧ Passed p

theorem passBoth {src pre source : String} (cert : Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : Pass strict (script strict src) :=
  ⟨pre,source,_,_,congrArg (script strict) bind,comment,cert.tree.source,cert.parsed,
    sound cert.tested⟩
end Staged
end JsProof.Test262.TypedRABFill
