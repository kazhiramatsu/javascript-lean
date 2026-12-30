import Test262TemporalDisplayEventsSource

/-!
The receiver has the same live slots for all invocations. The private
observer heap records the complete log from each bag and produces
an actual sequence of primitive values, before the result can be
discarded. The method must also produce a valid string each time.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDisplayEvents
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii)
open TemporalLex (Reader take word string endTest)
open TemporalInvalid (Realm Site Live Ready New MemberLookup Enters)
open TemporalBagEvents (Bag Events Hint Steps Reads events verify results)
open TemporalStringPrecision (Bound bound site)
open Objects.Temporal.Options (Field Step)
open Objects.Temporal.Rounding (Mode)
open StringPrecision (Setting Printed)

def Call.approved (v : Payload) (c : Call) :=
  (Options.readOrder .display v.family).any fun xs =>
    verify c.options (reads xs) &&
    TemporalBagEvents.checkLog (events c.options (reads xs)) c.expected &&
    (configuration c.options xs).any fun cfg => rendered cfg v (withZone c.options xs)

def check (p : Program) :=
  (site p.input.family).target.admitted && !p.calls.isEmpty &&
    p.input.evaluate.any (fun v => p.calls.all (Call.approved v))

variable {S : Type} {r : Realm} {w t : World S} {i : ObjectId}
  {p : Program} {c : Call} {v : Payload} {xs : List Call}

structure Displayed (v : Payload) (c : Call) : Prop where
  answer : ∃ order cfg text,
    Plan v.family c.options order c.expected cfg ∧ Exact cfg v (withZone c.options order) text

theorem display (ok : c.approved v = true) : Displayed v c := by
  unfold Call.approved at ok
  cases first : Options.readOrder .display v.family with
  | none => rw [first] at ok; cases ok
  | some ys =>
    rw [first] at ok
    dsimp only [Option.any] at ok
    rw [Bool.and_eq_true,Bool.and_eq_true] at ok
    obtain ⟨⟨trace,same⟩,res⟩ := ok
    cases h : configuration c.options ys with
    | none => rw [h] at res; cases res
    | some cfg =>
      rw [h] at res
      obtain ⟨s,form⟩ := printed (c := cfg) (v := v) (zone := withZone c.options ys) res
      exact ⟨ys,cfg,s,plan first trace same h,form⟩

inductive Invocations (r : Realm) (w : World S) (i : ObjectId) (v : Payload) : List Call → Prop where
  | done : Invocations r w i v []
  | step {c : Call} {xs : List Call} : MemberLookup r (site v.family) w i →
      (∀ args, Enters (site v.family) w i args) → w.internal i = some v →
      Displayed v c → Invocations r w i v xs → Invocations r w i v (c::xs)

theorem invocations (ok : xs.all (Call.approved v) = true)
    (live : Live r (site v.family) w) (ready : Ready r w v.family i) (value : w.internal i = some v) :
    Invocations r w i v xs := by
  induction xs with
  | nil => exact .done
  | cons x tail ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .step (ready.method live rfl) (TemporalInvalid.enters ready) value
      (display ok.1) (ih ok.2)

def Executed (strict : Bool) (r : Realm) (p : Program) (w t : World S) :=
  ∃ i v, New r w p.input i t ∧ Bound strict "instance" (.object i) ∧
    p.input.evaluate = some v ∧ Ready r t v.family i ∧ t.internal i = some v ∧
    Invocations r t i v p.calls ∧ w.extendsHeap t

def Verified (strict : Bool) (p : Program) :=
  (site p.input.family).target.Listed ∧ p.calls.isEmpty = false ∧
    ∀ {S : Type} {r} {w : World S}, Live r (site p.input.family) w → ∃ t, Executed strict r p w t

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨listed,more⟩,calls⟩ := ok
  refine ⟨TemporalBuiltin.listed listed,by rw [Bool.not_eq_true'] at more; exact more,?_⟩
  intro S r w live
  cases start : p.input.evaluate with
  | none => rw [start] at calls; cases calls
  | some v =>
    rw [start] at calls
    have valid := TemporalConstruct.valid start
    obtain ⟨i,t,made,state⟩ := World.created w r.prototype (v := v) valid.2.2.2
    have grow := state.2.2.2.2.2.2
    have ready : Ready r t v.family i := ⟨v,state.2.2.2.1,rfl,state.1,state.2.2.1⟩
    have later : Live r (site v.family) t := by rw [valid.2.2.1]; exact live.preserved grow
    exact ⟨t,i,v,⟨v,start,valid,made,state⟩,bound _ _ _,start,ready,state.2.2.2.1,
      invocations calls later ready state.2.2.2.1,grow⟩

theorem realized {strict} (h : Verified strict p) :
    ∃ r, ∃ w t : World Unit, Live r (site p.input.family) w ∧ Executed strict r p w t := by
  have g := TemporalInvalid.Example.live (site p.input.family)
  obtain ⟨t,res⟩ := h.2.2 g
  exact ⟨_,_,t,g,res⟩

end JsProof.Test262.TemporalDisplayEvents
