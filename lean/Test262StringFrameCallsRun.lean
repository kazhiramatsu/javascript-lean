import Test262StringPosition

/-! Closed Script declarations have distinct names and no parameters.
A call resolves its declaration before entering a fresh local scope.
The return is discarded. Local bindings and counter history disappear
on exit, but object identities, allocations and symbol supply survive.
No argument expression can call another declaration. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

namespace JsProof.Test262.StringFrameCalls
open StringScripts (World)
open StringPosition (library)

structure Decl where
  name : String
  body : StringScripts.Program
  deriving Repr, Lean.ToExpr

structure Program where
  declarations : List Decl
  calls : List String
  deriving Repr, Lean.ToExpr

def resolve (ds : List Decl) (x : String) :=
  (ds.find? (fun f => f.name == x)).map Decl.body

def enter (h : World) : World :=
  { h with extra := { h.extra with locals := [], ticks := [] } }

def leave (h t : World) : World :=
  { t with extra := { t.extra with locals := h.extra.locals, ticks := h.extra.ticks } }

theorem fresh (h : World) :
    (enter h).extra.locals = [] ∧ (enter h).extra.ticks = [] ∧ (enter h).nodes = h.nodes :=
  ⟨rfl, rfl, rfl⟩

theorem restored (h t : World) :
    (leave h t).extra.locals = h.extra.locals ∧ (leave h t).extra.ticks = h.extra.ticks ∧
    (leave h t).nodes = t.nodes ∧ (leave h t).extra.issued = t.extra.issued :=
  ⟨rfl, rfl, rfl, rfl⟩

def run (ds : List Decl) : World → List String → Option World
  | h, [] => some h
  | h, x :: xs => do
    let body ← resolve ds x
    let t ← StringScripts.run library (enter h) body
    run ds (leave h t) xs

inductive Calls (ds : List Decl) : World → List String → World → Prop where
  | nil : Calls ds h [] h
  | cons : resolve ds x = some body →
      StringScripts.Runs library (enter h) body t →
      Calls ds (leave h t) xs u → Calls ds h (x :: xs) u

theorem called {ds : List Decl} {h u : World} {xs : List String}
    (ok : run ds h xs = some u) : Calls ds h xs u := by
  induction xs generalizing h with
  | nil => cases ok; exact .nil
  | cons x xs ih =>
    obtain ⟨_,hit,tail⟩ := Objects.Assign.bind_some_iff.mp ok
    obtain ⟨_,done,more⟩ := Objects.Assign.bind_some_iff.mp tail
    exact .cons hit (StringScripts.runs done) (ih more)

def check (p : Program) : Bool :=
  (run p.declarations StringScripts.initial p.calls).isSome

def Verified (p : Program) : Prop :=
  library.Specified ∧ ∃ u, Calls p.declarations StringScripts.initial p.calls u

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : run p.declarations StringScripts.initial p.calls with
  | none => rw [hit] at ok; cases ok
  | some t => exact ⟨StringPosition.specified, t, called hit⟩

end JsProof.Test262.StringFrameCalls
