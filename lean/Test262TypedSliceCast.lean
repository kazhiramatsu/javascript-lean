import Test262TypedSliceCastDelivery

/-!
Full slices whose explicit constructor selects another element type.
The helper visits every mutable factory in harness order. Keep the
choice of endianness, float16 availability and factory features open.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSliceCast
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory address)
open ByteConversions (Column atIndex)
open TypedSpecies (Input original sourceBuffer outputBuffer resultId customId)
open TypedArrayIndex (Prepared Snapshot)
open DataViews (Bytes zeros)
open TypedArrays.Species (big)
open TypedSpeciesDefault (fresh fresh_length)
open TypedSetSameResize (exact)
open TypedSetCopy (Pair slots load)
open TypedArrays.Window (Invoked)

def allows (p : Program) (k : Element) : Bool :=
  let alt := other p.family k
  decide (k ≠ alt ∧ address .constructor k ≠ address .constructor alt ∧ big alt = big k) &&
    p.cells.all (exact alt)

def verify (p : Program) :=
  p.valid && decide (p.family ≠ .all ∧ 0 < p.cells.length ∧ p.cells.length ≤ 10) &&
    (p.family.elements true).all (allows p)

structure Called (p : Program) (k alt : Element) (f : Factory) (le : Bool)
    (mem : Bytes) : Prop where
  different : address .constructor k ≠ address .constructor alt
  edits : Installed
  method : TypedSpecies.Inherited (p.sample.request.layout k f) .slice
  bounds : TypedArrays.Window.Prepared (TypedWindow.ops .absent) (original p k f) query
      TypedWindow.initial (.normal (allCells p.cells.length),TypedWindow.initial)
  built : Native alt p.cells.length
  current : Pair (original p k f) (fresh alt p.cells.length) p.cells.length p.cells.length
  sliced : Invoked (ops (original p k f) alt p.cells.length) (original p k f)
    (allCells p.cells.length) stored
      (.normal (.copy (fresh alt p.cells.length) (original p k f) 0 p.cells.length),returned)
  transferred : Delivery (original p k f) (fresh alt p.cells.length) le mem p.cells

def Passed (p : Program) :=
  p.family ≠ .all ∧ TypedSpecies.Complete p (fun k => Called p k (other p.family k)) false

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,Values.checked_all] at ok
  obtain ⟨⟨valid,family,positive,small⟩,all⟩ := ok
  refine ⟨family,TypedSpeciesDefault.uniform valid ?_⟩
  intro k f le mem member ready
  have conversion := all k member
  rw [allows,Bool.and_eq_true,decide_eq_true_eq] at conversion
  obtain ⟨⟨diff,names,same⟩,can⟩ := conversion
  let alt := other p.family k
  have pair : Pair (original p k f) (fresh alt p.cells.length) p.cells.length p.cells.length :=
    TypedSetCopy.pair (a:=original p k f) (b:=fresh alt p.cells.length)
      (show (0 : Nat) ≠ 10 by decide)
      (fun bad => False.elim ((show (11 : Nat) ≠ 13 by decide) bad))
      (TypedSpecies.length ready) (fresh_length ..)
  exact ⟨names,installed,TypedSpecies.lookup _ _,bounds ready,native ..,pair,
    invoked same rfl pair positive,delivery ready small diff can pair⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedSliceCast
