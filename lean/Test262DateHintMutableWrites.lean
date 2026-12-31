import Test262DateHintMutableApply

/-! Ordinary strict and loose writes to the two writable properties.
Function expressions allocate a new function and prototype pair. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.DateHintMutable
open Objects Objects.Dates
open Values (Number Text Datum)
open GeneratorMeta (key V flag str)
open DateHintRealm (symbol fn)
open Dates.CallNow (Reading)

inductive Rhs where
  | method (checkReceiver : Bool) (x : Datum)
  | empty
  | constant (x : Datum)
  deriving Lean.ToExpr

def callback (i : ObjectId) :=
  fn.put (key "prototype") (.data (.object (i+1)) true false false)

def instanceProto (i : ObjectId) :=
  ({prototype:=some 7} : Object).put (key "constructor") (.data (.object i) true false true)

def buildFn (s : State) (check : Bool) (x : Datum) :=
  let i := s.next
  let t := (s.fresh (callback i)).fresh (instanceProto i)
  t.register i (if check then .checked s.receiver x else .constant x)

def evaluate (s : State) : Rhs → V × State
  | .method check x => (.object s.next,buildFn s check x)
  | .empty => (.object s.next,s.fresh {prototype:=some 7})
  | .constant x => (.primitive x,s)

inductive Evaluated (s : State) : Rhs → V → State → Prop where
  | method {t : State} : t = buildFn s check x →
      s.heap.node s.next = none → t.heap.node s.next = some (callback s.next) →
      t.heap.node (s.next+1) = some (instanceProto s.next) →
      t.methods s.next = some (if check then .checked s.receiver x else .constant x) →
      Evaluated s (.method check x) (.object s.next) t
  | empty : s.heap.node s.next = none →
      Evaluated s .empty (.object s.next) (s.fresh {prototype:=some 7})
  | constant : Evaluated s (.constant x) (.primitive x) s

theorem evaluatedRhs {s rhs v t} (ok : evaluate s rhs = (v,t)) : Evaluated s rhs v t := by
  cases rhs with
  | constant => cases ok;exact .constant
  | empty => cases ok;exact .empty (s.heap.allocate_fresh {prototype:=some 7})
  | method check x =>
    cases ok
    have inc : (s.fresh (callback s.next)).next = s.next+1 := by
      change (s.heap.nodes ++ [_]).length = _
      rw [List.length_append];rfl
    refine .method rfl (s.heap.allocate_fresh (callback s.next))
      (Heap.allocate_preserves (s.heap.node_allocate _) _) ?_ ?_
    · rw [← inc]
      exact (s.fresh _).heap.node_allocate _
    · change (if s.next = s.next then _ else _) = _
      rw [ite_eq_left rfl]

def writeKey (text : Bool) :=
  if text then Conversion.toStringKey else Conversion.valueOfKey

def write (s : State) (text : Bool) (rhs : Rhs) : Option State := do
  guard (required s.heap 0 (key "prototype") (.object 1))
  let (v,m) := evaluate s rhs
  let (.normal true,h) ← Objects.set inert m.heap 1 (writeKey text) v (.object 1) 1 | none
  return {m with heap:=h}

def Written (s : State) (text : Bool) (rhs : Rhs) (t : State) :=
  IntrinsicOwn.Reads s.heap 0 (key "prototype") (.object 1) ∧
  ∃ v m h, Evaluated s rhs v m ∧
    Set inert m.heap 1 (writeKey text) v (.object 1) 1 (.normal true,h) ∧ t = {m with heap:=h}

theorem written {s text rhs t} (ok : write s text rhs = some t) : Written s text rhs t := by
  obtain ⟨_,prototype,rest⟩ := Assign.bind_some_iff.mp ok
  refine ⟨requiredRead (guarded prototype),?_⟩
  dsimp only at rest
  cases e : evaluate s rhs with
  | mk v m =>
    rw [e] at rest
    obtain ⟨⟨answer,h⟩,applied,eq⟩ := Assign.bind_some_iff.mp rest
    cases answer with
    | normal b =>
      cases b <;> cases eq
      exact ⟨v,m,h,evaluatedRhs e,set_iff.mpr applied,rfl⟩
    | _ => cases eq

end JsProof.Test262.DateHintMutable
