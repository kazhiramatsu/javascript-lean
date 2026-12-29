import Test262TemporalSlotDispatch

/-!
A helper callback is invoked separately for each protected calendar.
Use the same source program and an arbitrary current heap. A successful
return can allocate a new result but cannot change an old getter.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSlot
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point)
open TemporalInvalid (Realm Site Live)
open TemporalOptions (Clean fieldKey)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)
open TemporalTypes (Bag Part)
open GeneratorMeta (V key ascii)
open TemporalRound (Held Created)
open TemporalInvalid (Op)

variable {S : Type}

structure Action (strict : Bool) (r : Realm) (p : Program) (i g h : ObjectId)
    (w z : World S) : Prop where
  arguments : p.args.all (fits p.site) = true
  protectedValue : p.args.any supplied = true
  target : TemporalBuiltin.Resolved strict w.heap r.root r.fn p.site.target
  callable : r.calls r.fn = true
  effect : ∃ js xs t out, Sequence r i w p.args js xs t ∧ Ready r t i p.args js xs ∧
    Enter r p.site t js ∧ Reads t i g h p.args js xs ∧ Computed p.site.op xs out ∧
    Returned r t out p.assertion z

theorem chosen {o : Option α} {f : α → Bool} (ok : o.any f = true) :
    ∃ v, o = some v ∧ f v = true := by
  cases o with
  | none => cases ok
  | some v => exact ⟨v,rfl,ok⟩

theorem run {r : Realm} {p : Program} {w : World S} {i g h tag}
    (strict : Bool) (live : Live r p.site w) (clean : TemporalTypes.Clean r w)
    (obj : Tagged r w tag i g h) (ok : check p = true) :
    ∃ z, Action strict r p i g h w z ∧ w.extendsHeap z := by
  unfold check at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨_,args⟩,passed⟩,recvr⟩,hit⟩ := ok
  obtain ⟨xs,vs,rest⟩ := chosen hit
  obtain ⟨answer,result,valid⟩ := chosen rest
  obtain ⟨js,t,events,ready,wt⟩ := bind r w i vs
  obtain ⟨z,posted,tz⟩ := finishCall r t valid
  have reads := ready.read (obj.more wt) (clean.preserved wt)
  exact ⟨z,⟨args,passed,live.resolved strict,live.callable,⟨_,_,_,_,events,ready,
    entry ready (live.preserved wt) recvr,reads,computed result,posted⟩⟩,World.append wt tz⟩

def fixtures : List Input :=
  let id := Literal.text iso
  let y := Literal.integer 2000
  let m := Literal.integer 5
  let d := Literal.integer 2
  [⟨.date,[y,m,d,id]⟩,
   ⟨.dateTime,[y,m,d,.integer 12,.integer 34,.integer 56,.integer 987,.integer 654,.integer 321,id]⟩,
   ⟨.monthDay,[m,d,id]⟩,⟨.yearMonth,[y,m,id]⟩,
   ⟨.zonedDateTime,[.big 1000000000000000000,.text (ascii "UTC"),id]⟩]

def usable (a : Input) := a.evaluate.any fun x => decide (calendar x = some iso)

theorem prepared : fixtures.all usable = true := by rfl

end JsProof.Test262.TemporalSlot
