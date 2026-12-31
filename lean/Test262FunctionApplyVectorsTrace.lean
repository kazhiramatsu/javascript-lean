import Test262FunctionApplyVectorsProbe

/-! The collection relation threads every accessor through to the function entry. The entry writes seenThis and appends its marker before invoking the borrowed map. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionApplyVectors
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)

open FunctionThis (Family)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme)
open Assign (indexKey lengthKey)
open FunctionDispatch.Effects (PrefixReads Measured Collected provide collected_iff)
open ArgumentScripts (withMethods calleeKey)
open FunctionCallVectors (same)
open FunctionDispatch.Effects (applyWith returned_iff Failed failed_iff)

def invoke (p : Plan) (h : World) (strict : Bool) (arg mark : V) :=
  applied (searchWith (getSlot p)) 4 (body strict mark) h arg

def Called (p : Plan) (h : World) (strict : Bool) (arg mark v : V) (t : World) :=
  ∃ xs w receiver s u, Collected (searchWith (getSlot p)) h 4 4 xs w ∧
    ArrayCallback.BindsThis (fun _ _ => none) 0 w strict arg receiver s ∧
    JSONForwardWrite.Pushed (capture s receiver) s.extra.steps mark u ∧
    Mapped strict u xs (.normal v,t)

theorem called {p h strict arg mark v t}
    (ok : invoke p h strict arg mark = some (.normal v,t)) : Called p h strict arg mark v t := by
  obtain ⟨xs,w,collected,run⟩ := returned.mp ok
  obtain ⟨⟨receiver,s⟩,bound,more⟩ := Assign.bind_some_iff.mp run
  obtain ⟨u,push,rest⟩ := Assign.bind_some_iff.mp more
  exact ⟨xs,w,receiver,s,u,collected,ArrayCallback.bindThis_iff.mp bound,appended push,mapped rest⟩

structure Fields where
  len : Nat
  a : V
  b : V
  c : V
  d : V
  deriving Repr, Lean.ToExpr

structure Expected where
  receiver : V
  log : Fields
  result : Fields
  deriving Repr, Lean.ToExpr

def matchesField (h : World) (i : ObjectId) (k : Key) (expected : V) :=
  match Objects.get inert h i k (.object i) h.nodes.length with
  | some (.normal v,_) => same v expected
  | _ => false

def SeenAt (h : World) (i : ObjectId) (k : Key) (expected : V) :=
  ∃ v, Get inert h i k (.object i) h.nodes.length (.normal v,h) ∧ same v expected = true

theorem readonly {h recvr d v t} (ok : Read inert h recvr d (.normal v,t)) : t = h := by
  cases ok <;> rfl

theorem seenAt {h i k v} (ok : matchesField h i k v = true) : SeenAt h i k v := by
  unfold matchesField at ok
  split at ok
  next x t read =>
    have got := get_iff.mpr read
    have unchanged : t = h := by
      obtain ⟨_,_,op⟩ := got
      exact readonly op
    cases unchanged
    exact ⟨x,got,ok⟩
  next => cases ok

def matchesFields (h : World) (i : ObjectId) (f : Fields) :=
  matchesField h i lengthKey (num f.len) &&
    matchesField h i (indexKey 0) f.a && matchesField h i (indexKey 1) f.b &&
    matchesField h i (indexKey 2) f.c && matchesField h i (indexKey 3) f.d

def Seen (h : World) (i : ObjectId) (f : Fields) :=
  SeenAt h i lengthKey (num f.len) ∧ SeenAt h i (indexKey 0) f.a ∧
    SeenAt h i (indexKey 1) f.b ∧ SeenAt h i (indexKey 2) f.c ∧ SeenAt h i (indexKey 3) f.d

theorem seen {h i f} (ok : matchesFields h i f = true) : Seen h i f := by
  obtain ⟨steps,d⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨steps,c⟩ := Bool.and_eq_true_iff.mp steps
  obtain ⟨steps,b⟩ := Bool.and_eq_true_iff.mp steps
  obtain ⟨n,a⟩ := Bool.and_eq_true_iff.mp steps
  exact ⟨seenAt n,seenAt a,seenAt b,seenAt c,seenAt d⟩

end JsProof.Test262.FunctionApplyVectors
