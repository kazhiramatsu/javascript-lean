import Test262TypedRABSetSourceFlow
import Test262IteratorFragments

/-!
The assignment to taFull and construction of the target precede
the family mismatch check. Even pairs skipped by continue must
reach this point. The outer flag visits the two allocation forms.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABSetSource
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Species (big)
open TypedArrayResize (format)
open TypedArrayIndex (Snapshot exactCell Filled)
open TypedSetCopy (Contents)
open TypedCtorCopy (readAt)
open DataViews (Bytes zeros)
open ForOf.Resize (scalar conversion)
open ByteConversions (Column atIndex)
open IteratorResizeEdit (cell pack unpackCells)
open IteratorResize (Buffer Region Image Name owner extent)
open IteratorRegrow (Views)
open IteratorStable (Setup)
open Resizable (Block)
open TypedRABOrigin (Cells Sampled Compared values column below)

open TypedArrays.Transfer (scalarOffset Runs rawOps remote Present offset_normal target_live bad_source)
open TypedSetCopy (slots load Pair)
open TypedSetTables (Transferred)
open TypedRABOrigin (edit Edited edited)
open TypedRABBatch (validate)
open TypedArrayFamily (Visits)
open ForOf.Resize (constructors)

def Command.asserts : Command → Bool
  | .check _ | .transfer _ _ true => true
  | _ => false

def seeded (p : Script) : Option Buffer :=
  edit (IteratorStable.empty p.setup.initial) (.write p.seed)

def begin (p : Script) : Packet :=
  ⟨((seeded p).map pack).getD [],initial⟩

def Script.ready (p : Script) :=
  p.setup.valid && (seeded p).isSome && p.commands.any Command.asserts

def verify (p : Script) := p.ready && check p.setup.views (begin p) p.commands

def Classified (e : Element) :=
  ∀ derived, TypedRABFill.bigBranch e derived = some (big e)

theorem classified (e : Element) : Classified e :=
  fun derived => (TypedRABFill.branch e derived).trans (congrArg some (TypedRABOrigin.kind e))

inductive Branch (p : Script) (fixed : Bool) (le : Bool) (d e : Element) (b : Block) : Prop where
  | skip : big e ≠ big d → Branch p fixed le d e b
  | copy : big e = big d → Steps p.setup.views fixed e d le (begin p) b zeros p.commands →
      Branch p fixed le d e b

structure Visit (p : Script) (fixed : Bool) (le : Bool) (d e : Element) : Prop where
  full : (TypedRABOrigin.full.view e).offset % e.bytes = 0 ∧
    (TypedRABOrigin.full.view e).Fits (p.setup.initial * e.bytes)
  helper : ∀ derived i, IteratorLocate.helper e derived i =
    some (IteratorResizeCallback.emitted (format e).big i)
  tested : ∃ s b,
    Edited (IteratorStable.empty p.setup.initial) e le (extent e p.setup.initial zeros)
      (.write p.seed) s b ∧
    pack s = (begin p).source ∧
    Constructed fixed d ∧ Scene fixed e d le (begin p) b zeros ∧
    Classified d ∧ Classified e ∧ Branch p fixed le d e b

structure Passed (p : Script) : Prop where
  setup : p.setup.Ready
  observed : p.commands.any Command.asserts = true
  loop : ∀ le enabled fixed, Visits
    (fun d => Visits (Visit p fixed le d) (constructors enabled)) (constructors enabled)

theorem sound {p : Script} (ok : verify p = true) : Passed p := by
  obtain ⟨ready,ran⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨valid,seen⟩ := Bool.and_eq_true_iff.mp ready
  obtain ⟨valid,init⟩ := Bool.and_eq_true_iff.mp valid
  have setup := Setup.ready valid
  cases prepared : seeded p with
  | none => rw [prepared] at init;cases init
  | some s =>
    have eq : pack s = (begin p).source := by rw [begin,prepared];rfl
    refine ⟨setup,seen,fun le enabled fixed => TypedArrayFamily.visits_iff.mpr ?_⟩
    intro d _
    apply TypedArrayFamily.visits_iff.mpr
    intro e _
    obtain ⟨b,loaded,image⟩ := edited (a:=.write p.seed)
      (IteratorStable.empty_image e le setup.size) prepared
    have scene : Scene fixed e d le (begin p) b zeros :=
      ⟨eq ▸ IteratorResizeEdit.transfer image,start fixed d le⟩
    refine ⟨IteratorResize.construct (r:=TypedRABOrigin.full) (Nat.zero_le _) e,
      IteratorLocate.helper_kind e,s,b,loaded,eq,constructed fixed d,scene,classified d,classified e,?_⟩
    by_cases same : big e = big d
    · exact .copy same (steps scene same ran)
    exact .skip same

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Script}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,parsed,sound ok⟩
end JsProof.Test262.TypedRABSetSource
