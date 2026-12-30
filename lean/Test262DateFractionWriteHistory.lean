import Test262DateFractionWriteAction
import Test262DateFieldsCalendar

/-! Each row starts from a fresh constructor with a signed integral
millisecond argument. Even a discarded result must execute normally,
store the new slot, and preserve earlier objects and ordinary properties. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.DateFractionWrite
open Objects Dates
open Values (Number)
open GeneratorMeta (key V)
open DateTable (Table)
open DateFields (Term truncate)
set_option exponentiation.threshold 4096

structure Row where
  millis : Int
  utc : Bool
  field : Field
  argument : Term
  expected : Option Number
  deriving Lean.ToExpr

def Row.compare (x : Row) (e : Epoch) :=
  match x.expected with
  | none => true
  | some expected => (DateFields.result e).sameValue expected

def startTime (x : Row) := Dates.Input.millis x.millis

def passes (x : Row) :=
  match (startTime x).eval,DateFields.number x.argument with
  | some e,some n =>
    match numericEdit (.set x.utc x.field) e [truncate n] with
    | some (.store out) => x.compare out
    | _ => false
  | _,_ => false

def accepted : List Row → Bool
  | [] => true
  | x::xs => passes x && accepted xs

structure Visit (r : Table) (x : Row) (w t : World S) (i : ObjectId)
    (prior : Epoch) (mid : World S) (n : Number) (out : Epoch) : Prop where
  constructor : Construct (startTime x) prior
  allocated : DateRealm.Created r.realm w prior i mid
  numbered : DateFields.Numbered x.argument n
  effect : Applied r x.utc x.field mid i n out t
  round : numericEdit (.set x.utc x.field) prior [truncate n] = some (.store out)
  after : DateRealm.Holds r.realm t i out
  returned : x.compare out = true
  previous : w.extendsHeap t

inductive History (r : Table) : World S → List Row → World S → Prop where
  | stop : History r w [] w
  | next : Visit r x w t i prior mid n out → History r t xs u → History r w (x :: xs) u

variable {r : Table} {x : Row} {xs : List Row} {w t : World S}

theorem visit (ready : DateTable.Ready r w) (ok : passes x = true) :
    ∃ t i prior mid n out, Visit r x w t i prior mid n out ∧ DateTable.Ready r t := by
  unfold passes at ok
  cases birth : (startTime x).eval with
  | none => rw [birth] at ok; cases ok
  | some prior =>
    cases input : DateFields.number x.argument with
    | none => rw [birth,input] at ok; cases ok
    | some n =>
      rw [birth,input] at ok
      cases calcResult : numericEdit (.set x.utc x.field) prior [truncate n] with
      | none => simp only [calcResult] at ok; cases ok
      | some a =>
        cases a with
        | leave => simp only [calcResult] at ok; cases ok
        | store out =>
          simp only [calcResult] at ok
          obtain ⟨i,mid,correct,alloc,active⟩ := DateTable.start ready birth
          obtain ⟨op,kept,final⟩ := applied active alloc.holds calcResult
          refine ⟨_,i,prior,mid,n,out,⟨correct,alloc,DateFields.numbered input,op,
            calcResult,final,ok,?_⟩,kept⟩
          refine ⟨alloc.extendsOld.1,fun j v node => ?_⟩
          have ne : j ≠ i := by
            intro eq
            rw [eq,alloc.fresh] at node
            cases node
          obtain ⟨same,old⟩ := alloc.extendsOld.2 j v node
          exact ⟨same,(op.frame.2 _ ne).trans old⟩

theorem runs (ready : DateTable.Ready r w) (ok : accepted xs = true) :
    ∃ t, History r w xs t ∧ w.extendsHeap t ∧ DateTable.Ready r t := by
  induction xs generalizing w with
  | nil => exact ⟨_,.stop,⟨rfl,fun _ _ node => ⟨node,rfl⟩⟩,ready⟩
  | cons x xs ih =>
    rw [accepted,Bool.and_eq_true] at ok
    obtain ⟨_,_,_,_,_,_,step,live⟩ := visit ready ok.1
    obtain ⟨u,done,frame,post⟩ := ih live ok.2
    exact ⟨u,.next step done,World.append step.previous frame,post⟩

end JsProof.Test262.DateFractionWrite
