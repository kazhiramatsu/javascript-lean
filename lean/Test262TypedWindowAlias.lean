import Test262TypedWindowAliasAnswers
import Test262TypedWindowAliasRead

/-!
Readonly observations with the default mutable roster, and the shared
write-through programs with the immutable factory explicitly excluded.
Every visit has a concrete construction and both storage byte orders.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindowAlias
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot Filled region)
open TypedSetCopy (Contents)
open TypedArrays.Window (Method Request Span Bound)
open TypedSpecies (Input original resultId sourceBuffer outputBuffer selection)
open TypedWindow (output op rebase post)
open TypedArraySetup (factories tracks)
open TypedSpan (Every every)

def verify (a : Area) (p : Program) : Bool :=
  let n := p.input.cells.length
  decide (p.probe.area = a) && p.input.sample.check && decide (n ≤ 10) &&
    p.probe.plan n false && p.probe.plan n true &&
    (p.input.family.elements true).all (fun e => p.probe.check p.input.cells e)

def selected (q : Probe) (flags : Features) :=
  if q.mutableOnly then factories .mutable flags else flags.factories

structure Passed (a : Area) (p : Program) : Prop where
  profile : p.probe.area = a
  visited : ∀ flags : Features, (p.probe.mutableOnly = false → flags.immutable = false) →
    ∀ half, Every (fun f => Visits (fun e => ∀ le, ∃ mem,
      Executed p.input p.probe e f le mem ∧ Answered p.input e f le mem p.probe)
      (p.input.family.elements half)) (selected p.probe flags)

theorem verified {area : Area} {p : Program} (ok : verify area p = true) : Passed area p := by
  rw [verify] at ok
  dsimp only at ok
  obtain ⟨prior,values⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨prior,tracking⟩ := Bool.and_eq_true_iff.mp prior
  obtain ⟨prior,fixed⟩ := Bool.and_eq_true_iff.mp prior
  obtain ⟨prior,limit⟩ := Bool.and_eq_true_iff.mp prior
  obtain ⟨route,valid⟩ := Bool.and_eq_true_iff.mp prior
  refine ⟨of_decide_eq_true route,?_⟩
  intro flags flag half
  apply every
  intro f seen
  have selectedHere : f ∈ factories .mutable flags := by
    rw [selected] at seen
    cases setting : p.probe.mutableOnly with
    | true => rw [setting] at seen;exact seen
    | false =>
      rw [setting] at seen
      rw [← TypedWindow.mutableOnly ⟨flag setting⟩]
      exact seen
  apply TypedArrayFamily.visits_iff.mpr
  intro e member le
  have full : e ∈ p.input.family.elements true := (p.input.family.admitted e true).mpr
    ⟨((p.input.family.admitted e half).mp member).1,.inl rfl⟩
  have plan : p.probe.plan p.input.cells.length (tracks f) = true := by
    cases tracks f
    · exact fixed
    · exact tracking
  obtain ⟨mem,ready⟩ := TypedArrayIndex.prepared (s:=p.input.sample) (flags:=flags)
    (half:=half) (f:=f) (k:=e) valid member selectedHere le
  have ran := executed ready plan
  exact ⟨mem,ran,answered ran (of_decide_eq_true limit) ((checked_all _ _).mp values e full)⟩

def Pass (area : Area) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse area ts = some p ∧ Passed area p

theorem passBoth {area : Area} {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse area ts = some p)
    (checked : verify area p = true) (mode : Bool) : Pass area mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedWindowAlias
