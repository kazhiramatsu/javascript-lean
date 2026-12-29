import Test262ArraySortResizeRead
import Test262ArraySortResizeFlow

/-!
Commands retain all effects of the actual ordinary method. The shared
TypedSortResize plan carries constructor layout, writer and comparison
declarations, and the required invocation and observation checks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open IteratorResize (Buffer Region Image owner extent)
open IteratorResize.Read (nat width)
open KeyedTable.Read (take Reader Atom)
open ByteConversions (Column)
open IteratorResizeEdit (pack unpackCells transfer Packet)
open TypedArrayResize (format)
open TypedSortResize (full writes numbers observes)
open IteratorResizeCallback (emitted cells)
open Resizable (Block)
open TypedArrays.NatSort (scalar datum sign)
open TypedArrays.Order (Allowed Query)
open TypedSortResize (Command Context Order Piece Script)
open TypedArrays.NatSort (Grade sort)
open IteratorStable (Setup)
open TypedSortResize (begin)
open DataViews (zeros)
def traceOK (c : Context) (s : Packet) : List Command → Bool
  | [] => true
  | a::rest =>
    match step c s a with
    | none => false
    | some next => traceOK c next rest

inductive Steps (c : Context) (e : Element) (le : Bool) :
    Packet → Block → List Command → Prop where
  | done : Image e le (unpackCells xs) b → Steps c e le xs b []
  | more : Transition c e le xs a b ys last → Steps c e le ys last rest →
      Steps c e le xs b (a::rest)

def verify (p : Script) :=
  p.ready && traceOK p.context (begin p.context) p.commands

def Complete (p : Script) (le : Bool) (e : Element) :=
  (full.view e).offset % e.bytes = 0 ∧ (full.view e).Fits (p.context.setup.initial * e.bytes) ∧
    Steps p.context e le (begin p.context)
      (extent e p.context.setup.initial zeros) p.commands

structure Passed (p : Script) : Prop where
  setup : p.context.setup.Ready
  invoked : p.commands.any Command.invokes = true
  observed : p.commands.any Command.observes = true
  loop : ∀ le enabled, TypedArrayFamily.Visits (Complete p le) (ForOf.Resize.constructors enabled)

theorem steps {c e le xs b commands} (image : Image e le (unpackCells xs) b)
    (ok : traceOK c xs commands = true) :
    Steps c e le xs b commands := by
  induction commands generalizing xs b with
  | nil => exact .done image
  | cons a rest ih =>
    rw [traceOK] at ok
    cases result : step c xs a with
    | none => rw [result] at ok;cases ok
    | some ys =>
      rw [result] at ok
      obtain ⟨last,proven⟩ := transition image result
      exact .more proven (ih proven.stored ok)

theorem sound {p : Script} (ok : verify p = true) : Passed p := by
  obtain ⟨ready,ran⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨front,observed⟩ := Bool.and_eq_true_iff.mp ready
  obtain ⟨init,called⟩ := Bool.and_eq_true_iff.mp front
  have setup := Setup.ready init
  refine ⟨setup,called,observed,fun le enabled => TypedArrayFamily.visits_iff.mpr ?_⟩
  intro e _
  obtain ⟨aligned,bounds⟩ := IteratorResize.construct (r:=full)
    (show full.endPos ≤ p.context.setup.initial from Nat.zero_le _) e
  exact ⟨aligned,bounds,steps (transfer (IteratorStable.empty_image e le setup.size)) ran⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Script}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,parsed,sound ok⟩
end JsProof.Test262.ArraySortResize
