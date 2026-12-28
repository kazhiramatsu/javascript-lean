import Test262TemporalRecordResult

/-!
The factory returns the new object itself. A prototype call converts
the bag before computing its result. In a comparison, the other operand
is copied on precisely the side of the conversion specified by the call.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalRecord
open Objects Objects.Temporal
open TemporalInvalid (Site Realm Fixture Attempt Operand Shared Ready)
open TemporalTypes (Part Bag Global TypeErrorInfo Clean Stored)
open TemporalWrong (Printable)
open TemporalText (Bound Expect)
open GeneratorMeta (V key ascii)
open Values (Text Datum)

variable {S : Type} {w u z : World S} {r : Realm} {e : TypeErrorInfo}
  {s : Site} {i j fn : ObjectId} {f : Family} {xs : Bag} {id : Text} {val : ISO.Reading}
variable {a : Attempt} {b : Option Fixture} {item : Operand} {p : Payload}
open TemporalText (Fresh Returned)
open TemporalInfinity (Along Sequence)
variable {strict : Bool} {step : Step} {out : ISO.Result}

inductive Copies (r : Realm) (w : World S) (v : ISO.Reading) (b : Option Fixture) :
    Attempt → World S → Prop where
  | direct : Copies r w v b .direct w
  | member {z : World S} : Fresh r w v z → Copies r w v b .receiver z
  | first {x : Operand} {p : Payload} {u z : World S} : Fresh r w v u → other b x = some p →
      Fresh r u ⟨p,.utc⟩ z → Copies r w v b (.compare true x) z
  | second {x : Operand} {z : World S} : Fresh r w v z → Copies r w v b (.compare false x) z

theorem copies {v : ISO.Reading} (entry : Entry r s b w i j a u) (valid : v.payload.valid = true) :
    ∃ z, Copies r u v b a z ∧ u.extendsHeap z := by
  obtain ⟨y,bag,uy⟩ := TemporalText.fresh r u valid
  cases a with
  | direct => exact ⟨_,.direct,World.unchanged _⟩
  | receiver => exact ⟨_,.member bag,uy⟩
  | compare first x =>
    cases first with
    | false => exact ⟨_,.second bag,uy⟩
    | true =>
      obtain ⟨p,hit,present⟩ := entry.valid
      obtain ⟨z,extra,yz⟩ := TemporalText.fresh r y (v := ⟨p,.utc⟩) present
      exact ⟨_,.first bag hit extra,World.append uy yz⟩
  | offset | plainTimeBag => cases entry

def Observed (fn j : ObjectId) (answer : ISO.Result) (x : Assertion) (w z : World S) :=
  (x.interpolate = true → TemporalWrong.Displayed w fn (.object j)) ∧
    acceptsResult x.target answer = true ∧ w = z

def Call (strict : Bool) (r : Realm) (s : Site) (b : Option Fixture) (i j fn : ObjectId)
    (xs : Bag) (id : Text) (step : Step) (w z : World S) :=
  TemporalBuiltin.Resolved strict w.heap r.root r.fn s.target ∧ r.calls r.fn = true ∧
    ∃ u v y answer m, Entry r s b w i j step.attempt u ∧ Read u j s.family xs id ∧
      Decoded s.family xs v ∧ Copies r u v b step.attempt y ∧ Passed s v b step answer ∧
      Returned r y answer m ∧ Sequence (Observed fn j answer) step.tests m z

theorem invokeStep (strict : Bool) (live : Global r e s w) (ctx : Bound r w s b i)
    (store : Stored r (withCalendar id xs) j w) (clean : Clean r w) (printer : Printable w r fn)
    (known : CalendarId.Recognized id) (valid : Decoded s.family xs val)
    (h : Passed s val b step out) :
    ∃ z, Call strict r s b i j fn xs id step w z ∧ w.extendsHeap z := by
  obtain ⟨u,entered,wu⟩ := enter j live ctx h.legal
  have reads := read (store.preserved wu) (clean.preserved wu) valid known
  obtain ⟨y,built,uy⟩ := copies entered valid.valid
  obtain ⟨m,answer,ym⟩ := TemporalText.returned r y h.valid
  have wm := World.append wu (World.append uy ym)
  have each : Along (Observed fn j out) step.tests m := by
    intro x mem t mt
    have wt := World.append wm mt
    exact ⟨t,⟨fun _ => printable (store.preserved wt) (printer.later wt),
      h.matched x mem,rfl⟩,World.unchanged _⟩
  obtain ⟨z,tests,mz⟩ := TemporalInfinity.sequenceAt each 0
  exact ⟨z,⟨live.site.resolved strict,live.site.callable,u,val,y,out,m,entered,
    reads,valid,built,h,answer,tests⟩,World.append wm mz⟩

end JsProof.Test262.TemporalRecord
