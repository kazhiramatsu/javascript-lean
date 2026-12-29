import Test262TypedSliceAliasBytes

/-!
The verifier proves both the source mutation and the entire returned
view, including the untouched trailing cell. A frozen-source copy
cannot produce these results when source cells 1 and 2 differ.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSliceAlias
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open TypedArrays.Window (Forward Prepared Request Span)
open TypedSpecies (Input original resultId sourceBuffer selection)
open TypedArraySetup (factories tracks)
open TypedArrayResize (format)

open TypedSpan (Every every)
open TypedSetCopy (Contents)
open TypedArrays.Transfer (position)
open TypedWindow (rebase)

structure Execution (p : Program) (e : Element) (f : Factory) (le : Bool) (m : Bytes) : Prop where
  ready : TypedArrayIndex.Prepared p.input.sample e f le m
  invoke : Called p e f
  moved : Forward (position (original p.input e f).view cut.first)
    (position (dst e f).view 0) (rebase m) (cut.count*e.bytes) (bytes e m)
  observedLength : (dst e f).length = some p.expected.length
  observed : Contents (dst e f) le (bytes e m) p.expected
  changed : Contents (original p.input e f) le (bytes e m) p.sourceAfter

variable {p : Program} {e : Element} {f : Factory} {le : Bool} {m : Bytes}

theorem answer (ready : TypedArrayIndex.Prepared p.input.sample e f le m) :
    Contents (dst e f) le (bytes e m) p.answer := by
  intro i v hit
  match i with
  | 0 => cases hit;exact first ready 0 (by decide)
  | 1 => cases hit;exact first ready 1 (by decide)
  | 2 => cases hit;exact first ready 2 (by decide)
  | 3 => cases hit;exact last ready
  | _+4 => cases hit

theorem changed (ready : TypedArrayIndex.Prepared p.input.sample e f le m) :
    Contents (original p.input e f) le (bytes e m) p.sourceAfter := by
  intro i v hit
  match i with
  | 0 => cases hit;exact (unchanged p e f le m (i:=0) (by decide)).trans (ready.liveValue rfl 0 rfl)
  | 1 => cases hit;exact (unchanged p e f le m (i:=1) (by decide)).trans (ready.liveValue rfl 1 rfl)
  | 2 => cases hit;exact (sourceLane p e f le m 0).trans (first ready 0 (by decide))
  | 3 => cases hit;exact (sourceLane p e f le m 1).trans (first ready 1 (by decide))
  | 4 => cases hit;exact (sourceLane p e f le m 2).trans (first ready 2 (by decide))
  | 5 => cases hit;exact (sourceLane p e f le m 3).trans (last ready)
  | _+6 => cases hit

theorem rejects_frozen (ready : TypedArrayIndex.Prepared p.input.sample e f le m)
    (diff : p.x1 ≠ p.x2) :
    (result e f le m).value 1 ≠ (p.input.sample.snapshot e f le m).value 2 := by
  rw [first ready 1 (by decide),ready.liveValue (x:=p.x2) rfl 2 rfl]
  exact fun eq => diff (Objects.Value.primitive.inj eq)

def verify (p : Program) := p.input.sample.check && decide (p.expected = p.answer)

def Passed (p : Program) :=
  ∀ (flags : Features) half, Every (fun f => Visits (fun e => ∀ le, ∃ m,
    Execution p e f le m) (p.kind.elements half)) (factories .mutable flags)

theorem verified (ok : verify p = true) : Passed p := by
  obtain ⟨valid,values⟩ := Bool.and_eq_true_iff.mp ok
  have eq := of_decide_eq_true values
  intro flags half
  apply every
  intro f found
  apply TypedArrayFamily.visits_iff.mpr
  intro e seen le
  obtain ⟨m,ready⟩ := TypedArrayIndex.prepared (s:=p.input.sample) (flags:=flags)
    (half:=half) (f:=f) (k:=e) valid seen found le
  refine ⟨m,ready,called ready,targets _ _ _ _,?_,?_,changed ready⟩
  · rw [eq];exact length e f
  · rw [eq];exact answer ready

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedSliceAlias
