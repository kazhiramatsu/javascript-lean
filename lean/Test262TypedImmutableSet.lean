import Test262TypedImmutableSetRead
import Test262TypedImmutableSetLoop
import Test262TypedImmutableSetOverride
import Test262TypedImmutableGate

/-!
The immutable-only helper path, including both availability cases
of Reflect.set. Strict and non-strict scripts share their input format,
but an assertion of TypeError must agree with the actual Script mode.
Each output comparison uses a separate freshly initialized view.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableSet
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Immutable (Protection)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArrayIndex (Classified Snapshot Valid)
open TypedArrayWrite (fromView fromHeap)
open ByteConversions (Column atIndex)
open Assignments (ascii)
open Assign (indexKey)
open TypedImmutableIndex (descriptor)
open TypedArrays.Immutable (World)
open TypedImmutableGate (full Prepared column Converted Built)
open IteratorFragments (Spells Chunk)
open TypedImmutableGate (selected selection usable build prepare encodes converted)

def verify (p : Program) :=
  decide (2 ≤ p.source.length ∧ p.source.length ≤ 3 ∧ p.checks.reference = p.source ∧
    events true [] p.entries = p.checks.on ∧ events false [] p.entries = p.checks.off)
  && p.source.all usable && p.entries.all (fun r => r.input.accept) && proper p.chain p.overrides

def Program.log (p : Program) (reflect : Bool) := if reflect then p.checks.on else p.checks.off

def Check (p : Program) (locked : Protection) (a : Snapshot) :=
  Target locked a ∧ (∀ r ∈ p.entries, r.value.Loaded a) ∧
  (∀ reflect, Loop locked a reflect p.strict p.chain [] p.entries (p.log reflect) ∧
    Overrides reflect p.strict (p.log reflect) p.chain p.overrides)

def Ran (p : Program) (le : Bool) (e : Element) : Prop :=
  ∃ xs w, Converted e p.source xs ∧ Prepared e le xs w ∧
    Check p w.locked ⟨full e xs.length 1,le,w.bytes⟩ ∧
    Converted e p.checks.reference xs ∧ ∃ h, Built e le xs 6 h

def Passed (p : Program) :=
  ∀ (flags : Features), flags.immutable = true → selected flags = [.immutable] ∧
    ∀ le enabled, Visits (Ran p le) (Family.all.elements enabled)

theorem runs {p : Program} (ok : verify p = true) (le : Bool) (e : Element) : Ran p le e := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨lo,hi,same,on,off⟩,input⟩,keys⟩,tail⟩ := ok
  have size : (column e p.source).length = p.source.length := List.length_map ..
  have bound : (column e p.source).length ≤ 10 := by
    rw [size]
    exact Nat.le_trans hi (show 3 ≤ 10 by decide)
  have exact := encodes input e
  obtain ⟨_,built⟩ := build exact bound le 0
  obtain ⟨w,prepared⟩ := prepare built bound
  have target : Target w.locked ⟨full e (column e p.source).length 1,le,w.bytes⟩ :=
    ⟨rfl,prepared.protectedBytes,_,TypedImmutableGate.length ..,by rw [size]; exact lo,
      by rw [size]; exact hi⟩
  refine ⟨_,w,converted input e,prepared,⟨target,fun r _ => target.loaded r.value,?_⟩,?_,
    build exact bound le 6⟩
  · intro reflect
    refine ⟨?_,overrides tail _ _ _⟩
    have log : p.log reflect = events reflect [] p.entries := by
      cases reflect
      · exact off.symm
      · exact on.symm
    rw [log]
    exact ran target _ _ _ keys []
  · rw [same];exact converted input e

theorem verified {p : Program} (ok : verify p = true) : Passed p :=
  fun _ yes => ⟨selection yes,fun le _ => TypedArrayFamily.visits_iff.mpr fun e _ => runs ok le e⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.strict = strict ∧ Passed p

theorem passOne {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) (same : p.strict = mode) :
    Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,same,verified checked⟩

namespace Staged

structure Certificate (s : String) where
  tree : Chunk read true s
  program : Program
  parsed : grouped tree.items = some program
  tested : verify program = true

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ pre source items p, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ Spells read true items source ∧
    grouped items = some p ∧ p.strict = strict ∧ Passed p

theorem passOne {src pre source : String} (cert : Certificate source) (strict : Bool)
    (mode : cert.program.strict = strict) (bind : src = pre ++ source)
    (comment : headerOK pre = true) : Pass strict (script strict src) :=
  ⟨pre,source,_,_,congrArg (script strict) bind,comment,cert.tree.source,cert.parsed,
    mode,verified cert.tested⟩
end Staged
end JsProof.Test262.TypedImmutableSet
