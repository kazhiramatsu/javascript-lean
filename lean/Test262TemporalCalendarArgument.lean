import Test262TemporalCalendarProgram

/-!
Build the literal exactly once before the two comparisons. The
optional trailing timeZone property must not hide calendar. A fresh
ordinary object carries no Temporal slots, so the inherited-default
branch is bypassed by this own data property.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Test262.TemporalCalendar
open Objects Objects.Temporal
open TemporalInvalid (Site Realm Fixture Attempt Shared Ready)
open TemporalTypes (Fault Part Bag Global TypeErrorInfo)
open GeneratorMeta (V key ascii)
open Values (Text Datum)

variable {S : Type} {r : Realm} {w u t : World S} {x : V}
  {field : Bool} {f : Fault} {i : ObjectId} {a : Sample} {env : CalendarId.Host}
  {p : Program} {s : Site} {e : TypeErrorInfo} {v : V} {xs : List Cell} {c : Cell}
  {strict : Bool} {step : Attempt} {mode : Fault} {b : Option Fixture}

def record (r : Realm) (xs : Fields) (x : V) :=
  let o := TemporalInfinity.entry r xs.data .calendar x
  if xs.trailingUTC then
    o.put Part.timeZone.key (.fresh (text (ascii "UTC")))
  else o

theorem own (r : Realm) (xs : Fields) (x : V) :
    (record r xs x).own Part.calendar.key = some (.fresh x) := by
  unfold record TemporalInfinity.entry
  split
  · have ne : Part.calendar.key ≠ Part.timeZone.key := by decide
    rw [Object.own_put_other _ ne,Object.own_put]
  · rw [Object.own_put]

inductive Given (r : Realm) (w : World S) (x : V) : Option Fields → V → World S → Prop where
  | direct : Given r w x none x w
  | bag {props} : Given r w x (some props) (.object w.heap.nodes.length)
      (w.push (record r props x) none)

inductive Locate (w : World S) (x : V) : Bool → V → Prop where
  | direct : Locate w x false x
  | bag {j} : w.internal j = none →
      (∀ call, Get call w.heap j (key "calendar") (.object j) 2 (.normal x,w.heap)) →
      Locate w x true (.object j)

theorem given (r : Realm) (w : World S) (x : V) (props : Option Fields) :
    ∃ v t, Given r w x props v t ∧ w.extendsHeap t ∧
      ∀ u, t.extendsHeap u → Locate u x props.isSome v := by
  cases props with
  | none => exact ⟨_,_,.direct,World.unchanged _,fun _ _ => .direct⟩
  | some data =>
    obtain ⟨_,node,slot,ext⟩ := World.push_state w (record r data x) none
    refine ⟨_,_,.bag,ext,?_⟩
    intro z e
    obtain ⟨found,internal⟩ := e.2 _ _ node
    exact .bag (internal.trans slot) fun _ => ⟨_,Search.own found (own r data x),Objects.Read.data⟩

inductive Entry (r : Realm) (s : Site) (w : World S) (i : ObjectId) (v : V) :
    Attempt → World S → Prop where
  | direct : s.op = .fromString → Entry r s w i v .direct w
  | compare {first other j z t} : s.op = .compare →
      TemporalInvalid.Evaluate r w i other j z → Ready r z s.family j →
      TemporalInvalid.BeforeString r z j first t → Entry r s w i v (.compare first other) t
  | member : s.op.proto = true → TemporalInvalid.MemberLookup r s w i →
      TemporalInvalid.Enters s w i [v] → Entry r s w i v .receiver w

theorem enter (live : TemporalInvalid.Live r s w) (shared : Shared r w s b i)
    (ok : legal s b step = true) (v : V) :
    ∃ t, Entry r s w i v step t ∧ w.extendsHeap t := by
  cases step with
  | direct => exact ⟨_,.direct (of_decide_eq_true ok),World.unchanged _⟩
  | compare first other =>
    change Attempt.admitted s b (.compare first other) = true at ok
    rw [Attempt.admitted,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨_,_,eval,ready,wz⟩ := TemporalInvalid.evaluate shared ok.2
    obtain ⟨_,before,zt⟩ := TemporalInvalid.before first ready
    exact ⟨_,.compare ok.1 eval ready before,World.append wz zt⟩
  | receiver =>
    change Attempt.admitted s b .receiver = true at ok
    simp only [Attempt.admitted,Bool.and_eq_true] at ok
    have ready := shared ok.2
    exact ⟨_,.member ok.1.1 (ready.method live ok.1.1) (TemporalInvalid.enters ready _),
      World.unchanged _⟩
  | offset | plainTimeBag => cases ok

end JsProof.Test262.TemporalCalendar
