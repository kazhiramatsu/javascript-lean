import Test262ArgumentIteratorFramesSpread

/-! Mutations run before the final observation. A read before deletion is evaluated against the original heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentIteratorFrames
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open DescriptorScripts (Statement Expr)
open ArgumentScripts (Frame Steps)
open GeneratorMeta (unpack repack)
open Iteration
open ArgumentIsolation (project nat)

inductive Action where
  | test (wanted : Bool)
  | update (c : Change)
  deriving Lean.ToExpr

def act (m : Frame) : Action → Option Frame
  | .test b => if contains m b then some m else none
  | .update c => change m c

def actions (m : Frame) : List Action → Option Frame
  | [] => some m
  | a::as => do actions (← act m a) as

def Has (m : Frame) (b : Bool) :=
  ∃ hit, Search (project m) m.id symbol 4 hit ∧ hit.isSome = b

inductive Acted : Frame → List Action → Frame → Prop
  | done {m} : Acted m [] m
  | query {m b as t} : Has m b → Acted m as t → Acted m (.test b::as) t
  | update {m c u as t} : ArgumentScripts.Transition false false m c.statement u →
      Acted u as t → Acted m (.update c::as) t

theorem acted {m as t} (ok : actions m as = some t) : Acted m as t := by
  induction as generalizing m with
  | nil => cases ok;exact .done
  | cons a as ih =>
    rw [actions] at ok
    obtain ⟨u,x,r⟩ := unpack ok
    cases a with
    | test b =>
      rw [act] at x
      split at x
      · rename_i h
        cases x
        exact .query (membership h) (ih r)
      · cases x
    | update c => exact .update (changed (c:=c) x).1 (ih r)

inductive Query where
  | has (wanted : Bool)
  | method
  | title (s : Text)
  | descriptor (f : ExpectedFlags)
  | steps (rs : List Result)
  | spread (ys : Option (List Nat)) (xs : List Item)
  deriving Lean.ToExpr

structure Body where
  before : List Action
  query : Query
  deriving Lean.ToExpr

def trial (q : Actuals) (m : Frame) : Query → Option Bool
  | .has b => some (contains m b)
  | .method => original m
  | .title s => some (title m s)
  | .descriptor f => flags m f
  | .steps rs => do
    let w ← beginValues m
    let _ ← stepList q w rs
    return true
  | .spread ys xs => spread q m ys xs

end JsProof.Test262.ArgumentIteratorFrames
