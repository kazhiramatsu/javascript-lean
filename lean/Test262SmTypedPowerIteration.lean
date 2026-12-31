import Test262SmTypedPowerRange

/-!
Hold the original backing fixed through all offsets and lengths. Induction over both the constructor loop and the inner assertion sequence gives exactly one fresh RangeError per visit. The displaced host result at the leading offset makes the first assertion fail.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedPower
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

open SmIntrinsicError (Checked Ready next)
open Values (Number Datum)
open TypedArrayStates (target targetId bufferId)
open TypedArraySetup (Request)
open TypedArrays (Capacity)
open TypedArrayFamily (projection address)
open TypedArrayStates (Layout callbackId)
open TypedArrays (Element)
open SmTypedLoop (Visits)
open Objects.Iteration
open TryCatch (World)

open SmTypedShell (Ctor Group roster)

open Objects.Compound.Power (Engine Inputs ExactAt)
open TypedArrays.Region (Constructed run Fault Extent)
open Compound.ArithmeticNumber (sum)


def Raised (engine : Engine) (c : Ctor) (p : Probe) (h t : World) :=
  Rejected engine c.element p ∧ Checked .range h t

def Row (engine : Engine) (ps : List Probe) (c : Ctor) (h t : World) :=
  SmTypedShell.Bound c ∧ Visits (Raised engine c) ps h t

def Observed (engine : Engine) (ps : List Probe) (t : World) :=
  SmTypedShell.Loop .native (Row engine ps) HarnessSelf.initial t

def Behavior (engine : Engine) (ps : List Probe) :=
  Buffers.Slots.create false 0 none = some block ∧
  DataViews.toIndex (.ofNat 0) = .ok 0 ∧
  ∃ t, Observed engine ps t

theorem series {engine} (accurate : Exact engine) {s} (ready : Ready s) (c : Ctor)
    (ps : List Probe) : ∃ t, Row engine ps c s t ∧ Ready t := by
  induction ps generalizing s with
  | nil => exact ⟨s,⟨SmTypedShell.bound _,.done⟩,ready⟩
  | cons p ps ih =>
    obtain ⟨t,⟨bound,tail⟩,post⟩ := ih (ready.after .range)
    exact ⟨t,⟨bound,.more ⟨rejected accurate _ _,ready.checked .range⟩ tail⟩,post⟩

theorem all {engine} (accurate : Exact engine) (ps : List Probe) : Behavior engine ps := by
  refine ⟨rfl,rfl,?_⟩
  have rows (cs : List Ctor) {s} (ready : Ready s) : ∃ t, Visits (Row engine ps) cs s t := by
    induction cs generalizing s with
    | nil => exact ⟨_,.done⟩
    | cons c cs ih =>
      obtain ⟨u,head,preserved⟩ := series accurate ready c ps
      obtain ⟨t,rest⟩ := ih preserved
      exact ⟨t,.more head rest⟩
  obtain ⟨t,ok⟩ := rows (roster .native) SmIntrinsicError.initial
  exact ⟨t,SmTypedShell.loop_iff.mpr ok⟩

theorem visits {engine c ps s t} (ok : Visits (Raised engine c) ps s t) :
    t.nodes.length = s.nodes.length + ps.length ∧ ∀ p ∈ ps, Rejected engine c.element p := by
  induction ok with
  | done => exact ⟨rfl,fun _ h => by cases h⟩
  | more first _ ih =>
    constructor
    · rw [ih.1,first.2.effects.1,List.length_cons,Nat.add_assoc,Nat.add_comm 1]
    · intro p hit
      rcases List.mem_cons.mp hit with rfl|mem
      · exact first.1
      · exact ih.2 p mem

theorem Observed.count {engine ps t} (ok : Observed engine ps t) :
    t.nodes.length = HarnessSelf.initial.nodes.length + 10*ps.length := by
  rw [← SmTypedShell.sizes.1]
  exact SmTypedShell.Loop.count ok fun _ _ _ row => (visits row.2).1

theorem Observed.each {engine ps t c p} (ok : Observed engine ps t)
    (ctor : c ∈ roster .native) (hit : p ∈ ps) : Rejected engine c.element p := by
  obtain ⟨_,_,_,series⟩ := SmTypedShell.Loop.each ok ctor
  exact (visits series).2 p hit

theorem fails {ps : List Probe} (hit : leading ∈ ps) : ¬ Behavior displaced ps := by
  rintro ⟨_,_,_,ok⟩
  have first : Ctor.mk .int8 false ∈ roster .native := .head _
  exact counterexample (ok.each first hit)

theorem witnessed {ps : List Probe} (hit : leading ∈ ps) :
    ∃ engine, ¬ Behavior engine ps := ⟨displaced,fails hit⟩

end JsProof.Test262.SmTypedPower
