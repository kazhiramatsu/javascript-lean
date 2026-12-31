import Test262TemporalCalendarOrderOptions

/-!
The two argument values precede options creation. Both copies precede the relativeTo lookup, including for identical records. Preserve the actual order of the expected number and call result in SameValue.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarOrder
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalConstruct (Input)
open TemporalInvalid (Realm)
open TemporalTypes (TypeErrorInfo)
open TemporalRelativeCalendar (Scope)
open TemporalRelativeType (point duration)
open TemporalRound (Point Held Created)
open TemporalDurationOrder (Names Agrees Expect find realmKey)
open TemporalPrecision (Bag Seen)
open CalendarOrder (compareAt Compared)
open GeneratorMeta (V key ascii unpack)
variable {S : Type} {w t u v z : World S} {i j k fn : ObjectId} {r : Realm} {e : TypeErrorInfo}
  {strict : Bool} {a b d : Duration} {day : Date} {x : String} {s : Text}
variable {bound : Option Date} {varId : Option ObjectId}
  {ref : Reference} {table : Names Duration} {env : Names ObjectId}

structure Pair where
  left : String
  right : String
  deriving Lean.ToExpr

structure Expected where
  first : Bool
  n : Int
  deriving Lean.ToExpr

def Expected.same (target : Expected) (n : Int) :=
  let answer := Number.ofInt n
  let wanted := Number.ofInt target.n
  if target.first then wanted.sameValue answer else answer.sameValue wanted

structure Anchored where
  pair : Pair
  ref : Reference
  expected : Expected
  deriving Lean.ToExpr

def checkAt (table : Names Duration) (bound : Option Date) (q : Anchored) :=
  (find q.pair.left table).any fun a => (find q.pair.right table).any fun b =>
    (q.ref.evaluate bound).any fun p => (compareAt p a b).any q.expected.same

structure Inputs (table : Names Duration) (bound : Option Date) (q : Anchored)
    (a b : Duration) (p : Date) (n : Int) : Prop where
  one : find q.pair.left table = some a
  two : find q.pair.right table = some b
  ref : q.ref.evaluate bound = some p
  value : compareAt p a b = some n
  answer : q.expected.same n = true

theorem selectSome {α : Type} {a : Option α} {f : α → Bool}
    (ok : a.any f = true) : ∃ x, a = some x ∧ f x = true := by
  cases a with
  | none => cases ok
  | some x => exact ⟨x,rfl,ok⟩

theorem inputs {q} (ok : checkAt table bound q = true) :
    ∃ a b p n, Inputs table bound q a b p n := by
  obtain ⟨a,left,rest⟩ := selectSome ok
  obtain ⟨b,right,rest⟩ := selectSome rest
  obtain ⟨p,day,rest⟩ := selectSome rest
  obtain ⟨n,value,same⟩ := selectSome rest
  exact ⟨a,b,p,n,left,right,day,value,same⟩

open TemporalDurationOrder (Copy copy)
open TemporalRelativeReject (Method)

structure ComparedAt (strict : Bool) (r : Realm) (fn : ObjectId) (env : Names ObjectId)
    (varId : Option ObjectId) (q : Anchored) (w v : World S) : Prop where
  listed : Method.compare.site.target.Listed
  resolved : TemporalBuiltin.Resolved strict w.heap r.root r.fn Method.compare.site.target
  callable : r.calls r.fn = true
  body : ∃ i j k opt t u a b p n,
    find q.pair.left env = some i ∧ find q.pair.right env = some j ∧
    Argument strict r fn varId q.ref p w t k opt ∧
    Copy r t i a u ∧ Copy r u j b v ∧ Access r v p k opt ∧
    Compared p a b n ∧ q.expected.same n = true

theorem compare {q} (strict : Bool) (h : Ready r e fn w)
    (agree : Agrees r w table env) (haveDate : Available r w bound varId)
    (ok : checkAt table bound q = true) :
    ∃ v, ComparedAt strict r fn env varId q w v ∧ w.extendsHeap v := by
  obtain ⟨a,b,p,n,hit⟩ := inputs ok
  obtain ⟨i,left,one,va⟩ := agree.hit _ _ hit.one
  obtain ⟨j,right,two,vb⟩ := agree.hit _ _ hit.two
  obtain ⟨t,k,opt,create,wt,seen⟩ := argument strict h haveDate hit.ref
  obtain ⟨u,first,tu⟩ := copy (one.more wt) va
  obtain ⟨v,second,uv⟩ := copy (two.more (World.append wt tu)) vb
  have tv := World.append tu uv
  have live := h.base.initial.home.live
  have admitted : Method.compare.site.target.admitted = true := by decide
  exact ⟨_,⟨TemporalBuiltin.listed admitted,live.resolved strict,live.callable,i,j,k,opt,t,u,
    a,b,p,n,left,right,create,first,second,seen v tv,CalendarOrder.compared va vb hit.value,
    hit.answer⟩,World.append wt tv⟩

end JsProof.Test262.TemporalCalendarOrder
