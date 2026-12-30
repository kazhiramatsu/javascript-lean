import Test262StringPatternDirectObserve

/-! Keep comparisons in program order. A declaration-only Script
must complete normally and store the actual returned value. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringPatternDirect
open Objects
open Values (Text Datum)
open StringScripts (World)
open StringPatternPair (Argument)
open StringPattern (Method)

inductive Program where
  | declare (name : String) (base : Subject) (inv : Invocation)
  | compare (base : Subject) (r : Test) (more : List (Text × Test))
  deriving Lean.ToExpr

def run (h : World) : List (Text × Test) → Option World
  | [] => some h
  | (s,r)::rs => do run (← step h (.primitive (.text s)) r) rs

inductive Ran : World → List (Text × Test) → World → Prop where
  | done : Ran h [] h
  | more : Stepped h (.primitive (.text s)) r t → Ran t rs u → Ran h ((s,r)::rs) u

theorem ran (ok : run h rs = some u) : Ran h rs u := by
  induction rs generalizing h with
  | nil => cases ok; exact .done
  | cons p rs ih =>
    obtain ⟨s,r⟩ := p
    obtain ⟨t,first,rest⟩ := Assign.bind_some_iff.mp ok
    exact .more (stepped first) (ih rest)

def execute : Program → Option World
  | .declare name base inv => do
    let (v,h) ← receive base
    let (_,t) ← call h v inv
    guard (available t name)
    return t
  | .compare base r more => do
    let (v,h) ← receive base
    run (← step h v r) more

def check (p : Program) := (execute p).isSome

inductive Verified : Program → Prop where
  | declare : Received base v h → Called h v inv x t → Stored t name x →
      Verified (.declare name base inv)
  | compare : Received base v h → Stepped h v r t → Ran t more u →
      Verified (.compare base r more)

theorem verified (ok : check p = true) : Verified p := by
  cases e : execute p with
  | none => rw [check,e] at ok; cases ok
  | some t =>
    cases p with
    | declare =>
      obtain ⟨⟨v,h⟩,recv,rest⟩ := Assign.bind_some_iff.mp e
      obtain ⟨⟨x,u⟩,result,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨_,yes,_⟩ := Assign.bind_some_iff.mp rest
      exact .declare (received recv) (called result) (stored (GeneratorMeta.guarded yes) x)
    | compare =>
      obtain ⟨⟨v,h⟩,recv,rest⟩ := Assign.bind_some_iff.mp e
      obtain ⟨u,first,more⟩ := Assign.bind_some_iff.mp rest
      exact .compare (received recv) (stepped first) (ran more)

end JsProof.Test262.StringPatternDirect
