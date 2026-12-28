import Test262RegExpGridEntry

/-! The next row and its prior values are determined by the list.
Every successful visit includes the actual relational guard, both
reads, both assignments, all calls and the exact Number increment.
A terminating execution also reads the final guard. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpGrid
open Objects
open Values (Number)
open StringScripts (World)
open RegExpMatch (resolve resolved Resolved)

def visit (p : Program) (a i : Nat) (prior : Option Pair) (r : Pair) (h : World) :
    Option World := do
  if i < p.pairs.length ∧ p.pairs.length ≤ 2^53 ∧ resolve h (guardPath p a i) then
    let u ← extract p.names a i 0 p.names.first (prior.map Prod.fst) r.1 h
    let v ← extract p.names a i 1 p.names.second (prior.map Prod.snd) r.2 u
    let w ← calls v p.body
    next p.names i w
  else none

structure Visited (p : Program) (a i : Nat) (prior : Option Pair) (r : Pair)
    (h t : World) : Prop where
  guardRead : Resolved h (guardPath p a i)
  continues : (Number.ofNat i).lt (.ofNat p.pairs.length) = true
  body : ∃ u v w,
    Extracted p.names a i 0 p.names.first (prior.map Prod.fst) r.1 h u ∧
    Extracted p.names a i 1 p.names.second (prior.map Prod.snd) r.2 u v ∧
    Called v p.body w ∧ Advanced p.names i w t

theorem visited (ok : visit p a i prior r h = some t) : Visited p a i prior r h t := by
  unfold visit at ok
  split at ok
  next yes =>
    obtain ⟨less,small,refs⟩ := yes
    have safe := Nat.le_trans less small
    obtain ⟨u,first,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨v,second,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨w,body,inc⟩ := Assign.bind_some_iff.mp rest
    exact ⟨resolved refs,(Number.natural_lt (Nat.le_of_succ_le safe) small).trans
      (decide_eq_true less),u,v,w,extracted first,extracted second,called body,advanced safe inc⟩
  next => cases ok

def rows (p : Program) (a : Nat) : World → Nat → Option Pair → List Pair → Option World
  | h,i,_,[] =>
    if i = p.pairs.length ∧ i ≤ 2^53 ∧ resolve h (guardPath p a i) then some h else none
  | h,i,prior,r :: rs => do rows p a (← visit p a i prior r h) (i+1) (some r) rs

inductive Traversed (p : Program) (a : Nat) :
    World → Nat → Option Pair → List Pair → World → Prop where
  | stop : Resolved h (guardPath p a i) →
      (Number.ofNat i).lt (.ofNat p.pairs.length) = false →
      Traversed p a h i prior [] h
  | more : Visited p a i prior r h u → Traversed p a u (i+1) (some r) rs t →
      Traversed p a h i prior (r::rs) t

theorem traversed (ok : rows p a h i prior rs = some t) : Traversed p a h i prior rs t := by
  induction rs generalizing h i prior with
  | nil =>
    rw [rows] at ok
    split at ok
    next yes =>
      cases ok
      obtain ⟨eq,small,refs⟩ := yes
      apply Traversed.stop (resolved refs)
      rw [← eq,Number.natural_lt small small,decide_eq_false (Nat.lt_irrefl _)]
    next => cases ok
  | cons r rs ih =>
    rw [rows] at ok
    obtain ⟨u,one,more⟩ := Assign.bind_some_iff.mp ok
    exact .more (visited one) (ih more)

end JsProof.Test262.RegExpGrid
