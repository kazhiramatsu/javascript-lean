import Test262TypedRABBatchFlow

/-!
A single byte store evolves throughout a complete constructor turn.
Quantify over both endiannesses and each constructor roster.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABBatch
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent span)
open IteratorResizeCallback (emitted cells)
open IteratorStable (Mutation Setup setCell)
open IteratorRegrow (Views)
open IteratorResizeEdit (Mode Context Job)
open KeyedTable.Read (Reader take)
open ForOf.Resize (scalar conversion load)

open IteratorResizeEdit (pack unpackCells transfer)

open DataViews (zeros)
def begin (c : Context) := pack (IteratorStable.empty c.setup.initial)

def traceOK (c : Context) (big : Bool) (s : Packet) : List Command → Bool
  | [] => true
  | a::rest =>
    match step c big s a with
    | none => false
    | some next => traceOK c big next rest

inductive Steps (c : Context) (e : Element) (le : Bool) :
    Packet → Block → List Command → Prop where
  | done : Image e le (unpackCells xs) b → Steps c e le xs b []
  | more : Transition c e le xs a b ys last → Steps c e le ys last rest →
      Steps c e le xs b (a::rest)

def Script.ready (p : Script) := p.context.setup.valid && p.commands.any Command.asserts

def Script.ran (big : Bool) (p : Script) :=
  traceOK p.context big (begin p.context) p.commands

def verify (p : Script) := p.ready && p.ran false && p.ran true

def Complete (p : Script) (le : Bool) (e : Element) :=
  (∀ derived n, IteratorLocate.helper e derived n = some (emitted (format e).big n)) ∧
  Steps p.context e le (begin p.context)
    (extent e p.context.setup.initial zeros) p.commands

structure Passed (p : Script) : Prop where
  setup : p.context.setup.Ready
  observed : p.commands.any Command.asserts = true
  loop : ∀ le enabled, TypedArrayFamily.Visits (Complete p le) (ForOf.Resize.constructors enabled)

theorem steps {c e le xs b commands} (image : Image e le (unpackCells xs) b)
    (ok : traceOK c (format e).big xs commands = true) :
    Steps c e le xs b commands := by
  induction commands generalizing xs b with
  | nil => exact .done image
  | cons a rest ih =>
    rw [traceOK] at ok
    cases result : step c (format e).big xs a with
    | none => rw [result] at ok;cases ok
    | some ys =>
      rw [result] at ok
      obtain ⟨last,proven⟩ := transition image result
      exact .more proven (ih proven.stored ok)

theorem sound {p : Script} (ok : verify p = true) : Passed p := by
  obtain ⟨rest,big⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨front,regular⟩ := Bool.and_eq_true_iff.mp rest
  obtain ⟨init,observed⟩ := Bool.and_eq_true_iff.mp front
  have setup := Setup.ready init
  refine ⟨setup,observed,fun le enabled => TypedArrayFamily.visits_iff.mpr ?_⟩
  intro e _
  have ran : p.ran (format e).big = true := by
    cases (format e).big
    · exact regular
    · exact big
  exact ⟨IteratorLocate.helper_kind e,steps
    (transfer (IteratorStable.empty_image e le setup.size)) ran⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Script}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,parsed,sound ok⟩
end JsProof.Test262.TypedRABBatch
