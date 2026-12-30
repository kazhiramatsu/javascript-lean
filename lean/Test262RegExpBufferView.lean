import Test262RegExpBufferInvoke

/-! All observations are taken from the result of a search. The proof
replays that search in the ordinary object heap, retaining the selected
object, the post-call state and the corresponding own array field. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpBufferCall
open Objects RegExpBuffer
open Values (Text Number)
open RegExpExec (lastKey)
open StringScripts (World getter)
open RegExpSteps (ops)
open RegExpTemplate (path text)
open RegExpMatch (Resolved)
open RegExpCore (AnswerId Materialized Hit Result last)
open StringFlags (prototype)

inductive Observation where
  | found (expected : Bool)
  | first (expected : Text)
  | atIndex (expected : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

def compare (r : RegExpCore.Result) : Observation → Bool
  | .found b => decide (r.isSome = b)
  | .first v =>
    match r with
    | some a => decide (a.start.substring a.stop = v)
    | none => false
  | .atIndex i =>
    match r with
    | some a => decide (a.start.index = i)
    | none => false

inductive Observed (t : World) : AnswerId → Observation → Prop where
  | test (a : AnswerId) : Observed t a (.found a.isSome)
  | first : t.node i = some o → o.own RegExpExec.zeroKey = some (.fresh (text v)) →
      Observed t (some i) (.first v)
  | index : t.node i = some o → o.own RegExpUnit.indexKey = some (.fresh (index n)) →
      Observed t (some i) (.atIndex n)

theorem observed {h s t r a e}
    (stored : Materialized ops.arrayPrototype s 0 h r (.normal a,t))
    (ok : compare r e = true) : Observed t a e := by
  cases stored with
  | absent =>
    cases e with
    | found b =>
      have same : false = b := of_decide_eq_true ok
      subst b;exact .test none
    | first | atIndex => cases ok
  | found alloc fresh data fields =>
    cases e with
    | found b =>
      have same : true = b := of_decide_eq_true ok
      subst b;exact .test _
    | first v =>
      unfold compare at ok
      dsimp only at ok
      cases of_decide_eq_true ok
      exact .first data fields.full
    | atIndex n =>
      unfold compare at ok
      dsimp only at ok
      cases of_decide_eq_true ok
      exact .index data fields.index

def verify (p : Rule) (s : Text) (n : Nat) (e : Observation) : Option Nat := do
  let r ← selectHit p s n
  if compare r e then some (finalIndex p n r) else none

def Called (p : Rule) (s : Text) (n : Nat) (e : Observation) (m : Nat) :=
  ∀ {h : World} {i}, h.node i = some (holder n) →
    ∃ a t, Executed .ecma2025 ops p h i s (.normal a,t) ∧
      t.node i = some (holder m) ∧ Frame h i t ∧ Observed t a e

theorem called {p s n e m} (ok : verify p s n e = some m) : Called p s n e m := by
  obtain ⟨r,selectedHit,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next same =>
    cases rest
    intro h i old
    obtain ⟨a,t,ran,node,frame,_,out⟩ := (selected selectedHit).execute old
    exact ⟨a,t,ran,node,frame,observed out same⟩
  next => cases rest

end JsProof.Test262.RegExpBufferCall
