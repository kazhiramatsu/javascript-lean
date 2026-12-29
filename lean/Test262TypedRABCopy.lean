import Test262TypedRABCopyEditions
import Test262IteratorFragments

/-!
Use the ECMA-262 2026 copy loop, with a separate 2025 contrast.
The count and iteration direction follow the refreshed byte length.
Every loop in a Script receives a fresh backing block per constructor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABCopy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block Resize)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Image extent)
open IteratorStable (Rule Writes empty)
open IteratorSearch (Edit argument start update)
open ArrayRange (Copy)
open TypedArrays.Ranges (Request Runs live original copy25 copy26)
open IteratorFragments (Spells Chunk)

def initial (e : Element) := extent e 4 zeros

def Scenario.check (r : Scenario) :=
  r.good && (run r (empty 4) r.actions).isSome

def Run (r : Scenario) (le : Bool) (e : Element) :=
  ((r.view.view e).offset % e.bytes = 0 ∧ (r.view.view e).Fits (4*e.bytes)) ∧
    ∃ s b, Trace r e le (empty 4) (initial e) r.actions s b ∧ Image e le s b

theorem execute {r : Scenario} (ok : r.check = true) (le : Bool) (e : Element) :
    Run r le e := by
  obtain ⟨good,result⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨IteratorResize.construct (by
    rw [Scenario.view,IteratorSearch.view];cases r.fixed <;> decide) e,?_⟩
  cases h : run r (empty 4) r.actions with
  | none => rw [h] at result;cases result
  | some s =>
    exact ⟨s,traced good (IteratorStable.empty_image e le (by decide : 4 ≤ 8)) h⟩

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
end JsProof.Test262.TypedRABCopy
