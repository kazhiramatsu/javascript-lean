import Test262TypedWindowGateEffect

/-!
Consuming the whole helper and verifying the initialized receiver
suffices because the ordered failures hold uniformly for all zero-length
receivers and both choices of method and error position.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindowGate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness View)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories tracks)
open TypedArrayStates (Layout bufferId targetId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open TypedArrayResize (format)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Window (Method Request Span Bound)
open TypedArrays.Species (Arguments Produced Sufficient)
open TypedSpecies (Input original resultId sourceBuffer outputBuffer selection)
open TypedSpeciesDefault (fresh returned produced)

open TypedWindow (Event Memory Setup symId firstId secondId ops initial emit raise)

def verify (p : Program) := p.input.sample.check

structure Failed (w : Witness) (m : Method) (stop : Bool) (c : Cause) : Prop where
  exact : TypedArrays.Window.Prepared (ops c.setup) w (request m stop c) initial (expected c)
  abrupt : ∀ cut h, ¬ TypedArrays.Window.Prepared (ops c.setup) w
    (request m stop c) initial (.normal cut,h)
  thrown : c ≠ .symbol → (expected c).1 = .throwValue (.object initial.nodes.length) ∧
    (expected c).2.nodes = initial.nodes ++ [{prototype:=some 8}]

structure Visit (p : Program) (e : Element) (f : Factory) : Prop where
  lookup : TypedSpecies.Inherited (p.input.sample.request.layout e f) (TypedWindow.op p.method)
  build : ∀ le, ∃ mem, TypedArrayIndex.Prepared p.input.sample e f le mem
  run : TypedRange.Sequence (Failed (original p.input e f) p.method p.stop) p.steps

def Passed (p : Program) := TypedWindow.Roster p.family (Visit p)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  refine TypedWindow.roster (fun flags half e kind f maker => ?_)
  have built := TypedArrayIndex.prepared (flags:=flags) (half:=half)
    (s:=p.input.sample) (f:=f) (k:=e) ok kind maker
  obtain ⟨mem,ready⟩ := built false
  refine ⟨TypedSpecies.lookup _ _,built,TypedRange.sequence (fun c _ => ?_)⟩
  have effect := failure (TypedSpecies.length ready) p.method p.stop c
  exact ⟨effect,no_window effect,fresh_error c⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedWindowGate
