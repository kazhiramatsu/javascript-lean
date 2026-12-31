import Test262TemporalCalendarSumConvert

/-!
The receiver passes the brand check and the operand conversion succeeds. A calendar component prevents a time-only sum. The script catches a fresh RangeError from the same realm and retains the receiver.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarSum
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.CalendarSum (reason Excluded excluded)
open Resolution (save Saved)
open TemporalDurationExcess (action signs adjust Sign)
open TemporalInvalid (Realm Live MemberLookup Enters Caught)
open TemporalDurationString (Stored Make make_duration)
open TemporalTypes (Bag Part Clean durationKeys duration)
open TemporalBuiltin (ValueSlot Resolved resolved)
open GeneratorMeta (V key ascii)
variable {S : Type} {w t u v z : World S} {i j k : ObjectId}
  {sub strict : Bool} {a b c d : Duration} {r : Realm} {xs : Locals} {ids : Ids} {name : String} {ns : List Int} {text : Text} {q : Argument} {msg : Text}

def Argument.label : Argument → String
  | .localId _ => "duration"
  | .record _ _ => "property bag"
  | .iso _ => "string"

def message (sub : Bool) (q : Argument) (left : Bool) (unit : String) : Text :=
  let method := if sub then "subtract " else "add "
  let who := if left then (if sub then "from receiver" else "to receiver") else q.label
  ascii ("should not " ++ method ++ who ++ " with " ++ unit)

def fails (sub : Bool) (xs : Locals) (name : String) (q : Argument) (msg : Text) :=
  (lookup name xs).any fun a => (q.read xs).any fun b =>
    q.allowed sub && decide (save b = some b) && signs sub b &&
    (reason a b).any fun (left,unit) => decide (message sub q left unit = msg)

structure Rejected (strict : Bool) (r : Realm) (w : World S) (ids : Ids) (name : String)
    (sub : Bool) (q : Argument) (msg : Text) (t : World S) : Prop where
  builtIn : (action sub).target.Listed
  resolved : Resolved strict w.heap r.root r.fn (action sub).target
  callable : r.calls r.fn = true
  trace : ∃ i a x u b v left unit,
    ids name = some i ∧ Stored r w i (.duration a) ∧
    MemberLookup r (action sub) w i ∧ Prepared r w ids q x u ∧
    Enters (action sub) u i [x] ∧ Converted r u sub q x b v ∧
    Saved b b ∧ Saved (adjust sub b) (adjust sub b) ∧
    Excluded a b left unit ∧ message sub q left unit = msg ∧
    Caught r v t ∧ Stored r t i (.duration a)

theorem rejectCall (strict : Bool) (h : Home r sub w) (locals : LiveBindings r w xs ids)
    (ok : fails sub xs name q msg = true) :
    ∃ t, Rejected strict r w ids name sub q msg t ∧ w.extendsHeap t := by
  unfold fails at ok
  cases lhs : lookup name xs with
  | none => rw [lhs] at ok; cases ok
  | some a =>
    rw [lhs,Option.any_some] at ok
    cases rhs : q.read xs with
    | none => rw [rhs] at ok; cases ok
    | some b =>
      rw [rhs,Option.any_some,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
      obtain ⟨⟨⟨allowed,saved⟩,sign⟩,hit⟩ := ok
      cases why : reason a b with
      | none => rw [why] at hit; cases hit
      | some p =>
        obtain ⟨left,unit⟩ := p
        rw [why,Option.any_some,decide_eq_true_eq] at hit
        obtain ⟨i,id,slot⟩ := locals name a lhs
        obtain ⟨x,u,v,prepared,wu,converted,uv⟩ :=
          convert h locals rhs allowed (of_decide_eq_true saved) sign
        have wv := World.append wu uv
        obtain ⟨t,err,vt⟩ := TemporalInvalid.caught (h.keep wv).live
        have wt := World.append wv vt
        have ready : TemporalInvalid.Ready r w (action sub).family i := slot.ready
        unfold signs at sign
        dsimp only at sign
        refine ⟨t,⟨?_,h.live.resolved strict,h.live.callable,i,a,x,u,b,v,left,unit,id,slot,
          ready.method h.live (by cases sub <;> rfl),prepared,
          TemporalInvalid.enters (ready.preserved wu) _,converted,
          Resolution.saved (of_decide_eq_true saved),Resolution.saved (of_decide_eq_true sign).1,
          excluded why,hit,err,slot.keep wt⟩,wt⟩
        apply TemporalBuiltin.listed
        cases sub <;> decide

end JsProof.Test262.TemporalCalendarSum
