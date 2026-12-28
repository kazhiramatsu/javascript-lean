import Test262RegExpSplitDynamicSite

/-! A checked history keeps effects after every caught abrupt completion.
It can inspect counters and textual logs as well as the returned array. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSplitDynamic
open Values (Datum)
open StringScripts (World)
open RegExpClosures (localVar)
open RegExpSplitBorrow (Request Ran ran)
open Objects.Assign (bind_some_iff)

abbrev Check := String × Datum

def agrees (h : World) (c : Check) : Bool :=
  match localVar h c.1 with
  | some (.primitive d) => Harness.same d c.2
  | _ => false

def Agrees (h : World) (c : Check) :=
  ∃ d, localVar h c.1 = some (.primitive d) ∧ Harness.same d c.2 = true

theorem agree (ok : agrees h c = true) : Agrees h c := by
  rw [agrees] at ok
  split at ok
  next d eq => exact ⟨d,eq,ok⟩
  next => cases ok

theorem every {xs : List Check} (ok : xs.all (agrees h) = true) : ∀ c ∈ xs, Agrees h c := by
  induction xs with
  | nil => intro _ impossible;cases impossible
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    intro c member
    cases member with
    | head => exact agree first
    | tail _ later => exact ih rest c later

structure Row where
  update : Mutation
  request : Request
  checks : List Check
  deriving Lean.ToExpr

structure Program where
  declarations : List Decl
  receiver : String
  target : Target
  rows : List Row
  deriving Lean.ToExpr

def step (s : Site) (h : World) (r : Row) : Option World := do
  let t ← change h r.update
  let u ← RegExpSplitBorrow.run s.ops t s.i r.request
  if r.checks.all (agrees u) then return u else none

def Step (s : Site) (h : World) (r : Row) (u : World) :=
  ∃ t, Changed h r.update t ∧ Ran s.ops t s.i r.request u ∧
    ∀ c ∈ r.checks, Agrees u c

theorem stepped (ok : step s h r = some u) : Step s h r u := by
  obtain ⟨t,first,rest⟩ := bind_some_iff.mp ok
  obtain ⟨w,call,rest⟩ := bind_some_iff.mp rest
  split at rest
  next good => cases rest;exact ⟨t,changed first,ran rfl call,every good⟩
  next => cases rest

def run (s : Site) : World → List Row → Option World
  | h,[] => some h
  | h,r :: rest => do
    let t ← step s h r
    run s t rest

inductive History (s : Site) : World → List Row → World → Prop where
  | nil : History s h [] h
  | cons : Step s h r t → History s t rest u → History s h (r :: rest) u

theorem history (hit : run s h rows = some u) : History s h rows u := by
  induction rows generalizing h with
  | nil => cases hit;exact .nil
  | cons r rest ih =>
    rw [run] at hit
    obtain ⟨t,first,next⟩ := bind_some_iff.mp hit
    exact .cons (stepped first) (ih next)

def evaluateScript (p : Program) : Option World := do
  let x ← load initial p.declarations
  let (s,t) ← setup x p.receiver p.target
  run s t p.rows

def check (p : Program) := (evaluateScript p).isSome

def Verified (p : Program) :=
  ∃ x s t u, Loaded initial p.declarations x ∧
    Ready x p.receiver p.target s t ∧ History s t p.rows u

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : evaluateScript p with
  | none => rw [hit] at ok;cases ok
  | some u =>
    obtain ⟨x,declared,rest⟩ := bind_some_iff.mp hit
    obtain ⟨⟨s,t⟩,made,done⟩ := bind_some_iff.mp rest
    exact ⟨x,s,t,u,loaded declared,ready made,history done⟩

end JsProof.Test262.RegExpSplitDynamic
