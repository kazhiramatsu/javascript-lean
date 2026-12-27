import Test262YieldSpreadData

/-!
A waiting state points into an already allocated array or object. Nested yields relay the next input without advancing a spread. Only the last resume in the chain performs the spread and evaluates the rest of the literal.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldSpread
open Values Objects

inductive Task where
  | array (target : ObjectId)
  | object (target : ObjectId) (tail : List Piece)
  deriving Repr

inductive Status where
  | start
  | waiting (relays : Nat) (task : Task)
  | sent
  | done
  deriving Repr

structure Segment where
  data : Data
  status : Status
  value : V
  done : Bool := false
  deriving Repr

def waiting (d : Data) (n : Nat) (task : Task) (v : V := .undef) : Segment :=
  ⟨d,.waiting n task,v,false⟩

def sent (d : Data) (i : ObjectId) : Segment := ⟨d,.sent,.object i,false⟩
def exhausted (d : Data) : Segment := ⟨d,.done,.undef,true⟩

def advanceObject (i : ObjectId) : Data → List Piece → Option Segment
  | d,[] => some (sent d i)
  | d,.spread n :: tail => some (waiting d n (.object i tail))
  | d,.field k v :: tail => do advanceObject i (← d.field i k v) tail

def beginLiteral (d : Data) : Literal → Option Segment
  | .array n =>
    let (i,t) := d.reserveArray
    some (waiting t n (.array i))
  | .object ps =>
    let (i,t) := d.reserveObject
    advanceObject i t ps

def resume (lit : Literal) (d : Data) (v : V) : Status → Option Segment
  | .start => beginLiteral d lit
  | .waiting (n+1) task => some (waiting d n task v)
  | .waiting 0 (.array i) => do return sent (← d.spreadArray i v) i
  | .waiting 0 (.object i tail) => do advanceObject i (← d.spreadObject i v) tail
  | .sent | .done => some (exhausted d)

inductive Advanced (i : ObjectId) : Data → List Piece → Segment → Prop where
  | empty : Advanced i d [] (sent d i)
  | pause : Advanced i d (.spread n :: rest) (waiting d n (.object i rest))
  | field : Data.field d i k v = some t → Advanced i t rest s →
    Advanced i d (.field k v :: rest) s

theorem advanced {i d ps s} : advanceObject i d ps = some s ↔ Advanced i d ps s := by
  constructor
  · intro ran
    induction ps generalizing d with
    | nil => cases ran; exact .empty
    | cons item tail ih =>
      cases item with
      | spread => cases ran; exact .pause
      | field =>
        rw [advanceObject] at ran
        obtain ⟨t,done,ran⟩ := unpack ran
        exact .field done (ih ran)
  · intro steps
    induction steps with
    | empty | pause => rfl
    | field done _ ih => rw [advanceObject]; exact repack done ih

inductive Resumed (lit : Literal) (d : Data) (v : V) : Status → Segment → Prop where
  | startArray : lit = .array n → d.reserveArray = (i,t) →
    Resumed lit d v .start (waiting t n (.array i))
  | startObject : lit = .object ps → d.reserveObject = (i,t) → Advanced i t ps s →
    Resumed lit d v .start s
  | relay : Resumed lit d v (.waiting (n+1) task) (waiting d n task v)
  | array : ArraySpread d i v t → Resumed lit d v (.waiting 0 (.array i)) (sent t i)
  | object : ObjectSpread d i v t → Advanced i t tail s →
    Resumed lit d v (.waiting 0 (.object i tail)) s
  | finish : Resumed lit d v .sent (exhausted d)
  | stay : Resumed lit d v .done (exhausted d)

theorem resumed {lit d v status s} (ok : resume lit d v status = some s) :
    Resumed lit d v status s := by
  cases status with
  | start =>
    cases lit with
    | array n =>
      rw [resume,beginLiteral] at ok
      cases pair : d.reserveArray with
      | mk i t =>
        rw [pair] at ok
        cases ok
        exact .startArray rfl pair
    | object ps =>
      rw [resume,beginLiteral] at ok
      cases pair : d.reserveObject with
      | mk i t =>
        rw [pair] at ok
        exact .startObject rfl pair (advanced.mp ok)
  | waiting n task =>
    cases n with
    | succ => cases ok; exact .relay
    | zero =>
      cases task with
      | array =>
        rw [resume] at ok
        obtain ⟨t,done,ok⟩ := unpack ok
        cases ok
        exact .array (array_spread done)
      | object =>
        rw [resume] at ok
        obtain ⟨t,done,ok⟩ := unpack ok
        exact .object (object_spread done) (advanced.mp ok)
  | sent => cases ok; exact .finish
  | done => cases ok; exact .stay

theorem Resumed.run {lit d v status s} (ran : Resumed lit d v status s) :
    resume lit d v status = some s := by
  cases ran with
  | startArray shape allocated => rw [shape,resume,beginLiteral,allocated]
  | startObject shape allocated advanced' =>
    rw [shape,resume,beginLiteral,allocated]; exact advanced.mpr advanced'
  | relay | finish | stay => rfl
  | array copied => rw [resume]; exact repack (array_spread_run copied) rfl
  | object copied advanced' =>
    rw [resume]; exact repack (object_spread_run copied) (advanced.mpr advanced')

theorem Resumed.unique {lit d v status s t}
    (a : Resumed lit d v status s) (b : Resumed lit d v status t) : s = t :=
  Option.some.inj (a.run.symm.trans b.run)

def Status.update (count amount : Nat) : Status → Nat
  | .start => count + amount
  | _ => count

structure StepResult where
  count : Nat
  segment : Segment
  deriving Repr

def next (body : Body) (d : Data) (count : Nat) (status : Status) (v : V) :
    Option StepResult := do
  let n := status.update count body.amount
  guard (decide (n ≤ 9007199254740991))
  let s ← resume body.literal d v status
  return ⟨n,s⟩

def Tick (body : Body) (d : Data) (count : Nat) (status : Status) (v : V) (r : StepResult) : Prop :=
  r.count = status.update count body.amount ∧ r.count ≤ 9007199254740991 ∧
  Resumed body.literal d v status r.segment

theorem tick_iff {body d count status v r} :
    next body d count status v = some r ↔ Tick body d count status v r := by
  constructor
  · intro ok
    rw [next] at ok
    obtain ⟨_,within,ok⟩ := unpack ok
    obtain ⟨s,step,ok⟩ := unpack ok
    cases ok
    exact ⟨rfl,of_decide_eq_true (allowed within),resumed step⟩
  · rintro ⟨eq,bound,ran⟩
    rw [next]
    cases r with
    | mk n s =>
      change n = _ at eq
      cases eq
      have small : status.update count body.amount ≤ 9007199254740991 := bound
      have good : (guard (decide (status.update count body.amount ≤ 9007199254740991)) :
          Option Unit) = some () := by rw [decide_eq_true small]; rfl
      refine repack good ?_
      exact repack ran.run rfl
end JsProof.Test262.YieldSpread
