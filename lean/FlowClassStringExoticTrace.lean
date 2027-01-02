import FlowClassStringExoticAssert
import FlowSeries

/-! A trace returns the heap immediately after initialization
    alongside its final heap. Every successful assertion preserves that
    precise heap, including a write probe followed by a deletion attempt. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringExotic.ExoticFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms fetch insist)
open Flow.OrdinaryAccess (get set)
open Flow.NoAccessors (forbid)
open BoxedBrand (Receiver Family State World initial freshId boxing)
open Values (Text Datum Number)
open PrimitiveHome (key)

open Objects.Compound.Power (Engine ExactAt)

def Trace (engine : Option Engine) (p : Setup) (xs : List Assertion) (h t : World) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.Series.compile (row engine p) xs) h) (Flow.VM.start (.done ()) t)

theorem trace_iff {p : Setup} {xs t} (made : Created p.text) (stored : p.Stored) :
    Trace none p xs p.after t ↔
      BigIntMethod.Visits (Assertion.Observed p) xs ∧ t = p.after := by
  rw [Trace,Flow.VM.execution_iff]
  induction xs with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => ⟨.nil,eq.symm⟩,fun ⟨_,eq⟩ => eq.symm⟩
  | cons x xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,one,tail⟩
      obtain ⟨seen,eq⟩ := (row_iff made stored).mp one
      rw [eq] at tail
      obtain ⟨rest,last⟩ := ih.mp tail
      exact ⟨.cons seen rest,last⟩
    rintro ⟨visit,eq⟩
    cases visit with
    | cons seen rest => exact ⟨_,(row_iff made stored).mpr ⟨seen,rfl⟩,ih.mpr ⟨rest,eq⟩⟩

theorem append {engine p xs ys h t} : Trace engine p (xs ++ ys) h t ↔
    ∃ u, Trace engine p xs h u ∧ Trace engine p ys u t := Flow.Series.trace_append

def program (engine : Option Engine) (p : Program) : Code World :=
  (provision p.setup).bind fun _ => .read fun h =>
    (Flow.Series.compile (row engine p.setup) p.tests).bind fun _ => .done h

def File (engine : Option Engine) (p : Program) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (program engine p) initial)
    (Flow.VM.start (.done p.setup.after) p.setup.after)

theorem file_iff {engine p} : File engine p ↔
    Created p.setup.text ∧ p.setup.Stored ∧
      Trace engine p.setup p.tests p.setup.after p.setup.after := by
  rw [File,Trace,Flow.VM.execution_iff,Flow.VM.execution_iff,program,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,init,rest⟩
    obtain ⟨_,_,all,done⟩ := Runs.bind_iff.mp (Runs.read_iff.mp rest)
    cases done
    obtain ⟨made,stored⟩ := provision_iff.mp init
    exact ⟨made,stored,all⟩
  rintro ⟨made,stored,run⟩
  exact ⟨_,_,provision_iff.mpr ⟨made,stored⟩,Runs.read_iff.mpr (.bind run .done)⟩

end JsProof.Test262.StringExotic.ExoticFlow
