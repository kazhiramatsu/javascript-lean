import Test262TypedSubDetachCreate
import Test262TypedSpan

/-!
Both Script modes run the same explicit receiver and direct method
calls. Include the helper's buffer paths only and exclude immutable
ones even when available. A wrong assertion throws before validation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSubDetach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness Capacity)
open TypedArrays.Window (Span Prepared)
open TypedArrays.Species (Arguments number Produced)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (Request Built Detached)
open TypedSpecies (sourceBuffer outputBuffer resultId customId symbol)
open TypedSpeciesDefault (fresh fresh_length)

theorem failed {p : Program} {e : Element}
    (bad : (arguments p e).values ≠ expected p e) :
    Produced (engine p e) (sample e) (arguments p e) (detach initial)
      (.throwValue TypedSpecies.error,final p e) := by
  refine .normal selected (.thrown ?_)
  dsimp only [engine]
  rw [ite_eq_left rfl,ite_eq_right bad]
  rfl

theorem refused {p : Program} {e : Element}
    (bad : (arguments p e).values ≠ expected p e) :
    ¬ Produced (engine p e) (sample e) (arguments p e) (detach initial)
      (.normal (fresh e 0),final p e) := by
  intro wrong
  cases TypedArrays.Species.unique (failed bad) wrong

structure Executed (p : Program) (f : Factory) (e : Element) : Prop where
  setup : Initial e f
  property : Installed
  endValue : Converted p.last
  saved : Prepared (ops p.last) (sample e) (request p) initial
    (.normal (window p),detach initial)
  oldView : DetachedSource e f
  result : Creation p e

def verify (p : Program) :=
  decide (p.first ≤ 128 ∧ p.last ≤ 128) &&
    decide (p.scale = 1 + min 1 p.first ∧ p.expected = min 1 p.last - min 1 p.first)

def Passed (p : Program) : Prop :=
  ∀ flags : Features, ∀ half,
    TypedSpan.Every (fun f => Visits (Executed p f) (Family.numeric.elements half))
      (TypedArraySetup.factories .buffers flags)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  have bounds := of_decide_eq_true a
  have reported := of_decide_eq_true b
  intro flags half
  apply TypedSpan.every
  intro f hit
  apply TypedArrayFamily.visits_iff.mpr
  intro e _
  exact ⟨ready hit e,installed,coerced _,prepared bounds e,
    detached e f,created reported e⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedSubDetach
