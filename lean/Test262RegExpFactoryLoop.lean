import Test262RegExpFactoryStep

/-! The prefix argument counts completed iterations, not a fuel
budget. Exiting requires the final condition read and a false test. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpFactory
open Objects
open Values (Number)
open StringFlags (Realm)
open RegExpMatch (Lookup)

def fill (p : Program) (a : ObjectId) (r : Realm) : Nat → Option Realm
  | 0 => some r
  | n+1 => do step p a n (← fill p a r n)

inductive Steps (p : Program) (a : ObjectId) (r : Realm) : Nat → Realm → Prop
  | zero : Steps p a r 0 r
  | succ : Steps p a r n u → Advanced p a n u t → Steps p a r (n+1) t

theorem steps (ok : fill p a r n = some t) : Steps p a r n t := by
  induction n generalizing t with
  | zero => cases ok; exact .zero
  | succ n ih =>
    obtain ⟨u,prior,one⟩ := Assign.bind_some_iff.mp ok
    exact .succ (ih prior) (advanced one)

def loop (p : Program) (a : ObjectId) (r : Realm) : Option Realm :=
  if p.count ≤ 128 then do
    let t ← fill p a r p.count
    if (counterRef p p.count).check t.heap then some t else none
  else none

structure Finished (p : Program) (a : ObjectId) (r t : Realm) : Prop where
  iterations : Steps p a r p.count t
  counter : (counterRef p p.count).Read t.heap
  stop : (Number.ofNat p.count).lt (Number.ofNat p.count) = false

theorem finished (ok : loop p a r = some t) : Finished p a r t := by
  unfold loop at ok
  split at ok
  next lim =>
    obtain ⟨u,body,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next hit =>
      cases rest
      have small := Nat.le_trans lim (show 128 ≤ 2^53 by decide)
      exact ⟨steps body,Lookup.read hit,(Number.natural_lt small small).trans
        (decide_eq_false (Nat.lt_irrefl p.count))⟩
    next => cases rest
  next => cases ok

end JsProof.Test262.RegExpFactory
