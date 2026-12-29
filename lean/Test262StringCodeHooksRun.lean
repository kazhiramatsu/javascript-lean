import Test262StringCodeHooksProjection

/-! Each var declaration writes a new ordinary object. The grammar
requires it immediately before its single use. No old object can be
referenced by a later hook. The body of the protected projection must
complete normally since both branches of its catch throw. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.StringCodeHooks
open Objects
open StringSplitOrder (Methods Entries)
open StringScripts (World)
open StringCalls (remember)

inductive Action where
  | compare (guarded : Bool) (index : Nat) (expected : Values.Datum)
  | shift (caught : Caught)
  deriving Repr, Lean.ToExpr

structure Row where
  name : String
  entries : Entries
  action : Action
  deriving Repr, Lean.ToExpr

def perform (ms : Methods) (h : World) (name : String) : Action → Option World
  | .compare _ i want => project ms h name i want
  | .shift want => do shift ms h (← h.extra.read name) want

inductive Performed (ms : Methods) (h : World) (name : String) : Action → World → Prop where
  | compared : Projected ms h name i want t → Performed ms h name (.compare false i want) t
  | normalTry : Projected ms h name i want t → Performed ms h name (.compare true i want) t
  | caught : h.extra.read name = some v → Shifted ms h v want t →
      Performed ms h name (.shift want) t

theorem performed (ok : perform ms h name act = some t) : Performed ms h name act t := by
  cases act with
  | compare guarded =>
    cases guarded
    · exact .compared (projected ok)
    · exact .normalTry (projected ok)
  | shift =>
    obtain ⟨v,found,hit⟩ := Assign.bind_some_iff.mp ok
    exact .caught found (shifted hit)

abbrev Program := List Row

def step (h : World) (r : Row) : Option World := do
  let (v,a,ms) ← StringSplitOrder.load h [] (.object r.entries)
  perform ms (remember r.name v a) r.name r.action

def Step (h : World) (r : Row) (t : World) :=
  ∃ v a ms, StringSplitOrder.Loaded h [] (.object r.entries) v a ms ∧
    (remember r.name v a).extra.read r.name = some v ∧
    Performed ms (remember r.name v a) r.name r.action t

theorem latest (name : String) (v : Objects.Value) (h : World) :
    (remember name v h).extra.read name = some v := by
  rw [StringScripts.State.read,StringScripts.State.binding]
  dsimp only [remember]
  rw [List.find?_cons,show (name == name) = true from decide_eq_true rfl]
  rfl

theorem stepped (ok : step h r = some t) : Step h r t := by
  obtain ⟨⟨v,a,ms⟩,hit,rest⟩ := Assign.bind_some_iff.mp ok
  exact ⟨v,a,ms,StringSplitOrder.loaded hit,latest _ _ _,performed rest⟩

def run (h : World) : Program → Option World
  | [] => some h
  | x :: xs => do
    let t ← step h x
    run t xs

inductive Ran : World → Program → World → Prop where
  | done : Ran h [] h
  | more : Step h x t → Ran t xs u → Ran h (x :: xs) u

theorem ran (ok : run h xs = some t) : Ran h xs t := by
  induction xs generalizing h with
  | nil => cases ok; exact .done
  | cons x xs ih =>
    obtain ⟨u,first,rest⟩ := Assign.bind_some_iff.mp ok
    exact .more (stepped first) (ih rest)

def check (p : Program) := (run StringCodes.initial p).isSome

def Verified (p : Program) := ∃ t, Ran StringCodes.initial p t

theorem verified (ok : check p = true) : Verified p := by
  cases e : run StringCodes.initial p with
  | none => rw [check,e] at ok; cases ok
  | some t => exact ⟨t,ran e⟩

end JsProof.Test262.StringCodeHooks
