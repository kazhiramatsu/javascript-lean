import Test262TypedImmutableDescriptorProbe

/-!
Bind the descriptor assertions to the exact source. Both probes
start from and preserve a single view prepared by the immutable
factory, for every element representation and byte order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableDescriptor
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Immutable (Protection World)
open TypedArrayFamily (Family Features Visits)
open TypedArrayIndex (Snapshot Valid Classified)
open TypedArrayWrite (fromHeap fromView)
open ByteConversions (Column atIndex)
open ForOf.Resize (scalar)
open TypedImmutableGate (full Prepared Converted build prepare)
open Assign (indexKey)
open KeyedTable.Read (take text Reader)
open TypedCallback.Read (binding finish)
open TypedImmutableGate.Read (construct compare onlyImmutable)

open TypedImmutableGate (selected selection)

def Checked (p : Program) (e : Element) (le : Bool) (w : World) :=
  let lane := view w e 2 le
  Written p.left e ∧ Written p.right e ∧
    Probe w.locked lane 0 (scalar e p.left.number) (scalar e (p.left.number-1)) p.left.flags ∧
    Probe w.locked lane 1 (scalar e p.right.number) (scalar e (p.right.number-1)) p.right.flags

def Ran (p : Program) (le : Bool) (e : Element) :=
  Converted e p.arguments (p.cells e) ∧ ∃ w, Prepared e le (p.cells e) w ∧ Checked p e le w

def Passed (p : Program) :=
  ∀ (flags : Features), flags.immutable = true → selected flags = [.immutable] ∧
    ∀ le enabled, Visits (Ran p le) (Family.all.elements enabled)

theorem runs {p : Program} (ok : verify p = true) (le : Bool) (e : Element) : Ran p le e := by
  obtain ⟨cast,exact⟩ := ready ok e
  have size : (p.cells e).length ≤ 10 := by change 2 ≤ 10;decide
  obtain ⟨_,wrote⟩ := build exact size le 0
  obtain ⟨w,bound⟩ := prepare wrote size
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  have x := good a e
  have y := good b e
  exact ⟨cast,w,bound,x.prints,y.prints,probe (i:=0) (c:=p.left) bound rfl (by decide) x,
    probe (i:=1) (c:=p.right) bound rfl (by decide) y⟩

theorem verified {p : Program} (ok : verify p = true) : Passed p :=
  fun _ yes => ⟨selection yes,fun le _ => TypedArrayFamily.visits_iff.mpr fun e _ => runs ok le e⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedImmutableDescriptor
