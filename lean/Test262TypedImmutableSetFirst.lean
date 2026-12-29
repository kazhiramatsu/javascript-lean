import Test262TypedImmutableSetFirstTrace

/-!
Diagnostic for the observed numeric-key mismatch. The pinned engine
first exits at the Float64Array Reflect.set assertion. The claim retains
the full proposal result and proves the unique disagreement location
under the separate returned-Boolean hypothesis. No assumption is made
about later assignments that the failing program never executes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableSetFirst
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

open TypedImmutableSet
open TypedArrayWrite (Primitive Reaches State Layout position)
open TypedImmutableGate (full Prepared column Converted)

open IteratorFragments (Spells)
open TypedArrays.Immutable (World)

def trace := [note 7,note 7]

def check (p : TypedImmutableSet.Program) := atFailure 7 p.entries &&
  decide (prior 7 [] p.entries = trace)

structure Failed (p : TypedImmutableSet.Program) (le : Bool) (w : World) : Prop where
  prepared : Prepared .float64 le (column .float64 p.source) w
  saved : ∀ r ∈ p.entries, r.value.Loaded
    ⟨full .float64 (column .float64 p.source).length 1,le,w.bytes⟩
  contrast :
    let a : Snapshot := ⟨full .float64 (column .float64 p.source).length 1,le,w.bytes⟩
    position a.record (.ofNat 10) = none ∧
    Stops w.locked a p.strict p.chain [] p.entries 7 trace ∧
    ∀ n log, Stops w.locked a p.strict p.chain [] p.entries n log → n = 7 ∧ log = trace

def First (p : TypedImmutableSet.Program) : Prop :=
  ∀ f : Features, f.immutable = true → TypedImmutableGate.selected f = [.immutable] ∧
  ∀ enabled, (Family.all.elements enabled).head? = some .float64 ∧
  ∀ le, ∃ w, Failed p le w

theorem first {p : TypedImmutableSet.Program} (ok : TypedImmutableSet.verify p = true) (order : check p = true) : First p := by
  intro f yes
  refine ⟨TypedImmutableGate.selection yes,fun enabled => ⟨rfl,?_⟩⟩
  intro le
  rw [TypedImmutableSet.verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨lo,small,_,_,_⟩,input⟩,keys⟩,_⟩ := ok
  have size : (column .float64 p.source).length = p.source.length := List.length_map ..
  have bound : (column .float64 p.source).length ≤ 10 := by
    rw [size];exact Nat.le_trans small (by decide)
  obtain ⟨_,made⟩ := TypedImmutableGate.build (TypedImmutableGate.encodes input .float64) bound le 0
  obtain ⟨w,ready⟩ := TypedImmutableGate.prepare made bound
  let a : Snapshot := ⟨full .float64 (column .float64 p.source).length 1,le,w.bytes⟩
  have target : Target w.locked a :=
    ⟨rfl,ready.protectedBytes,_,TypedImmutableGate.length ..,by rw [size];exact lo,
      by rw [size];exact small⟩
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at order
  have hit := stops target keys order.1 [] p.strict p.chain
  rw [order.2] at hit
  exact ⟨w,ready,fun r _ => target.loaded r.value,(out_of_bounds target).1,
    hit,fun _ _ other => other.unique hit⟩

def Difference (strict : Bool) (effective : String) : Prop :=
  Staged.Pass strict effective ∧
  ∃ pre source items p, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ Spells read true items source ∧ grouped items = some p ∧
    p.strict = strict ∧ Passed p ∧ First p

theorem diagnostic {src pre source : String} (cert : Staged.Certificate source) (strict : Bool)
    (mode : cert.program.strict = strict) (bind : src = pre ++ source)
    (comment : headerOK pre = true) (order : check cert.program = true) :
    Difference strict (script strict src) :=
  ⟨Staged.passOne cert strict mode bind comment,pre,source,_,_,
    congrArg (script strict) bind,comment,cert.tree.source,cert.parsed,
    mode,verified cert.tested,first cert.tested order⟩
end JsProof.Test262.TypedImmutableSetFirst
