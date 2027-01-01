import FlowTemporalRecordResult

/-!
The action path and its callable check precede entry, field access,
copying, calculation, return and observation. The same fresh record
survives each successful step, including copies for both comparisons.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRecordComposition
open Objects Objects.Temporal TemporalRecord
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalid (Site Realm Fixture Attempt Operand Ready)
open TemporalTypes (Part Bag Global TypeErrorInfo Clean Stored)
open TemporalWrong (Printable)
open TemporalInfinity (Sequence)
open GeneratorMeta (V key ascii)
open Values (Text Datum)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u z y m : World S} {r : Realm} {e : TypeErrorInfo}
  {s : Site} {i j fn : ObjectId} {f : Family} {xs : Bag} {id : Text} {val : ISO.Reading}
  {helpers strict : Bool} {p : TemporalRecord.Program} {a : Attempt} {b : Option Fixture}
  {step : TemporalRecord.Step} {answer : ISO.Result} {test : Assertion}

open TemporalWorld (path path_step)
variable {steps : List TemporalRecord.Step}

def call (strict : Bool) (r : Realm) (s : Site) (b : Option Fixture)
    (i j fn : ObjectId) (xs : Bag) (id : Text) (step : TemporalRecord.Step) : Code S Unit :=
  seq (path strict {} r.root r.fn s.target) <| seq (ensure (r.calls r.fn)) <|
    (intake r s b i j xs id step.attempt).bind fun val => result r s b j fn val step

theorem call_iff (bag : Stored r (withCalendar id xs) j w) (printer : Printable w r fn) :
    Runs sys (call strict r s b i j fn xs id step) w () t ↔
      Call strict r s b i j fn xs id step w t := by
  rw [call,path_step,test_step,Runs.bind_iff]
  constructor
  · rintro ⟨found,active,_,_,first,last⟩
    have prepared := intake_iff.mp first
    have ext := intake_frame prepared
    obtain ⟨_,entered,read,decoded,copied⟩ := prepared
    obtain ⟨_,_,passed,got,seen⟩ := (result_iff (bag.preserved ext) (printer.later ext)).mp last
    exact ⟨found,active,_,_,_,_,_,entered,read,decoded,copied,passed,got,seen⟩
  · rintro ⟨found,active,u,v,z,_,_,entered,read,decoded,copied,passed,got,seen⟩
    have prepared : Prepared r s b i j xs id step.attempt w v z :=
      ⟨u,entered,read,decoded,copied⟩
    have ext := intake_frame prepared
    exact ⟨found,active,v,z,intake_iff.mpr prepared,
      (result_iff (bag.preserved ext) (printer.later ext)).mpr ⟨_,_,passed,got,seen⟩⟩

theorem call_frame (h : Call strict r s b i j fn xs id step w t) : w.extendsHeap t := by
  obtain ⟨_,_,_,_,_,_,_,entered,_,_,copied,_,got,seen⟩ := h
  cases (observations seen).1
  exact World.append (entry_frame entered)
    (World.append (copies_frame copied) (TemporalTextComposition.finish_preserves got))

theorem calls_iff (bag : Stored r (withCalendar id xs) j w) (printer : Printable w r fn) :
    Runs sys (Flow.Series.compile (call strict r s b i j fn xs id) steps) w () t ↔
      Sequence (Call strict r s b i j fn xs id) steps w t :=
  series_iff call_frame (fun ext => call_iff (bag.preserved ext) (printer.later ext))

end JsProof.Test262.TemporalRecordComposition
