import Test262TypedSetOffsetRun
import Test262TypedSetOffsetRead
import Test262IteratorFragments

/-!
A single source environment remains in scope across the row sequence.
Each row is checked in isolation and reassembled under the same header.
This keeps long offset tables from requiring a large kernel reduction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetOffset
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout target targetId)
open KeyedTable.Read (Reader take text datum)
open ByteConversions (Column atIndex)
open Assignments (ascii)
open TypedCallback.Read (family binding same finish)
open TypedSetStore (Hooks State Memory)
open IteratorFragments (Spells Chunk)

def base (p : Program) :=
  decide (p.kind ≠ .all) && !p.rows.isEmpty && p.how.valid p.kind

def verify (p : Program) := base p && p.rows.all (checkRow p.kind p.how)

def Instance (p : Program) (f : Factory) (e : Element) : Prop :=
  ∀ le, ∃ h, p.how.ready e f le h ∧ Series p.kind e f le h p.how p.rows

structure Passed (p : Program) : Prop where
  nonempty : p.rows ≠ []
  constructors : ∀ flags half, ∀ f ∈ factories .mutable flags,
    Visits (Instance p f) (p.kind.elements half)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,base,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    decide_eq_true_eq] at ok
  obtain ⟨⟨⟨group,nonempty⟩,initial⟩,checks⟩ := ok
  refine ⟨?_,?_⟩
  · intro empty;rw [empty] at nonempty;cases nonempty
  intro flags half f choice
  apply TypedArrayFamily.visits_iff.mpr
  intro e seen le
  obtain ⟨h,made⟩ := prepared initial seen choice le
  exact ⟨h,made,complete checks group seen choice made⟩

namespace Staged

theorem done (k : Family) (s : Supply) : ([] : List Row).all (checkRow k s) = true := rfl

theorem add (k : Family) (s : Supply) (r : Row) (tail : List Row)
    (ok : checkRow k s r = true) (rest : tail.all (checkRow k s) = true) :
    (r :: tail).all (checkRow k s) = true := Bool.and_eq_true_iff.mpr ⟨ok,rest⟩

theorem closed (p : Program) (first : base p = true)
    (rows : p.rows.all (checkRow p.kind p.how) = true) :
    verify p = true := Bool.and_eq_true_iff.mpr ⟨first,rows⟩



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
    verified cert.tested⟩
end Staged
end JsProof.Test262.TypedSetOffset
