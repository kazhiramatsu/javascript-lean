import Test262TypedRABOriginFlow

/-!
The matrix loop visits target first, then source. Empty constructor
calls and the two instanceof tests precede a mismatch skip. All
same-content pairs run the entire evolving source history, including
both identical-kind clones and cross-kind conversions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABOrigin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayResize (format)
open TypedArrays.Species (big)
open ForOf.Resize (scalar conversion)
open TypedCtorCopy (readAt)
open TypedArrays.Transfer (lane Copied)
open DataViews (Bytes Stores)

open Resizable (Block)
open IteratorResize (Region Buffer Image Name)
open IteratorResizeEdit (pack)
open ForOf.Resize (load observed number_of_scalar)

open IteratorRegrow (Views)
open IteratorResize (extent owner)
open IteratorStable (Setup)
open IteratorResizeEdit (unpackCells)
open TypedRABBatch (perform Update Updated)

open TypedArrays.Copy (plan)
open TypedArrays.Construction (Initialized)

open DataViews (zeros)
open ForOf.Resize (constructors)
open TypedArrayFamily (Visits)

abbrev Packet := IteratorResizeEdit.Packet

def begin (p : Setup) := pack (IteratorStable.empty p.initial)

def check (vs : Views) (s : Packet) : List Command → Bool
  | [] => true
  | a::rest =>
    match step vs s a with
    | none => false
    | some next => check vs next rest

def Command.asserts : Command → Bool
  | .construct .. => true
  | _ => false

def Script.ready (p : Script) := p.setup.valid && p.commands.any Command.asserts

def verify (p : Script) := p.ready && check p.setup.views (begin p.setup) p.commands

inductive Steps (vs : Views) (e d : Element) (le : Bool) :
    Packet → Block → List Command → Prop where
  | done : Image e le (unpackCells xs) b → Steps vs e d le xs b []
  | more : Transition vs e d le xs b a ys last → Steps vs e d le ys last rest →
      Steps vs e d le xs b (a::rest)

structure Classified (e : Element) : Prop where
  called : Initialized e .absent ⟨none,0⟩
  result : ∀ derived, TypedRABFill.bigBranch e derived = some (big e)

theorem classified (e : Element) : Classified e :=
  ⟨.absent,fun derived => (TypedRABFill.branch e derived).trans (congrArg some (kind e))⟩

inductive Visit (p : Script) (le : Bool) (d e : Element) : Prop where
  | continued : Classified d → Classified e → big d ≠ big e → Visit p le d e
  | entered : Classified d → Classified e → big d = big e →
      (∀ derived i, IteratorLocate.helper e derived i = some (IteratorResizeCallback.emitted (format e).big i)) →
      Steps p.setup.views e d le (begin p.setup)
        (extent e p.setup.initial zeros) p.commands → Visit p le d e

structure Passed (p : Script) : Prop where
  setup : p.setup.Ready
  observed : p.commands.any Command.asserts = true
  loop : ∀ le enabled, Visits
    (fun d => Visits (Visit p le d) (constructors enabled)) (constructors enabled)

theorem steps {vs e d le xs b commands} (image : Image e le (unpackCells xs) b)
    (same : big e = big d) (ok : check vs xs commands = true) :
    Steps vs e d le xs b commands := by
  induction commands generalizing xs b with
  | nil => exact .done image
  | cons a rest ih =>
    rw [check] at ok
    cases result : step vs xs a with
    | none => rw [result] at ok;cases ok
    | some ys =>
      rw [result] at ok
      obtain ⟨last,proven⟩ := transition image same result
      exact .more proven (ih proven.stored ok)

theorem sound {p : Script} (ok : verify p = true) : Passed p := by
  obtain ⟨ready,ran⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨valid,seen⟩ := Bool.and_eq_true_iff.mp ready
  have setup := Setup.ready valid
  refine ⟨setup,seen,fun le enabled => TypedArrayFamily.visits_iff.mpr ?_⟩
  intro d _
  apply TypedArrayFamily.visits_iff.mpr
  intro e _
  by_cases same : big d = big e
  · exact .entered (classified d) (classified e) same (IteratorLocate.helper_kind e)
      (steps (IteratorResizeEdit.transfer (IteratorStable.empty_image e le setup.size)) same.symm ran)
  · exact .continued (classified d) (classified e) same

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Script}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,parsed,sound ok⟩
end JsProof.Test262.TypedRABOrigin
