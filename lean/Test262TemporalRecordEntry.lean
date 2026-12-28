import Test262TemporalRecordReads

/-!
Identify the actual other operand by reading its internal slot after
construction. On the second-argument path, clone the first object
before the property reads. A member call must resolve on its receiver.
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
open TemporalInvalid (Evaluate BeforeString MemberLookup Enters)

def other (b : Option Fixture) : Operand → Option Payload
  | .bound => b.bind fun ref => ref.input.evaluate
  | .fresh init => init.evaluate

def peer (b : Option Fixture) : Attempt → Option Payload
  | .compare _ x => other b x
  | .receiver => other b .bound
  | _ => none

theorem slot (ctx : Bound r w s b i) (avail : TemporalInvalid.initialized s.family b = true) :
    w.internal i = other b .bound := by
  cases b with
  | none => cases avail
  | some ref => exact ctx.value ref rfl

theorem evaluated (ctx : Bound r w s b i) (ok : TemporalInvalid.available s.family b item = true)
    (done : Evaluate r w i item j z) : z.internal j = other b item := by
  cases done with
  | ref => exact slot ctx ok
  | fresh made =>
    obtain ⟨v,hit,_,_,created⟩ := made
    exact created.2.2.2.1.trans hit.symm

inductive Entry (r : Realm) (s : Site) (b : Option Fixture) (w : World S) (i j : ObjectId) :
    Attempt → World S → Prop where
  | direct : s.op = .fromString → Entry r s b w i j .direct w
  | compare {first x k u z} : s.op = .compare →
      Evaluate r w i x k u → Ready r u s.family k → u.internal k = other b x →
      BeforeString r u k first z → Entry r s b w i j (.compare first x) z
  | member : s.op.proto = true → MemberLookup r s w i →
      Ready r w s.family i → w.internal i = other b .bound →
      Enters s w i [.object j] → Entry r s b w i j .receiver w

theorem enter (j : ObjectId) (live : Global r e s w) (ctx : Bound r w s b i)
    (ok : TemporalCalendar.legal s b a = true) :
    ∃ z, Entry r s b w i j a z ∧ w.extendsHeap z := by
  cases a with
  | direct => exact ⟨_,.direct (of_decide_eq_true ok),World.unchanged _⟩
  | compare first x =>
    change Attempt.admitted s b (.compare first x) = true at ok
    rw [Attempt.admitted,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨_,_,data,ready,wu⟩ := TemporalInvalid.evaluate ctx.ready ok.2
    obtain ⟨_,clone,uz⟩ := TemporalInvalid.before first ready
    exact ⟨_,.compare ok.1 data ready (evaluated ctx ok.2 data) clone,World.append wu uz⟩
  | receiver =>
    change Attempt.admitted s b .receiver = true at ok
    simp only [Attempt.admitted,Bool.and_eq_true] at ok
    have ready := ctx.ready ok.2
    exact ⟨_,.member ok.1.1 (ready.method live.site ok.1.1) ready (slot ctx ok.2)
      (TemporalInvalid.enters ready _),World.unchanged _⟩
  | offset | plainTimeBag => cases ok

theorem Entry.valid {first} (entry : Entry r s b w i j (.compare first item) z) :
    ∃ p, other b item = some p ∧ p.valid = true := by
  cases entry with
  | compare _ _ ready hit _ =>
    obtain ⟨v,slot,_,valid,_⟩ := ready
    exact ⟨_,hit.symm.trans slot,valid⟩

end JsProof.Test262.TemporalRecord
