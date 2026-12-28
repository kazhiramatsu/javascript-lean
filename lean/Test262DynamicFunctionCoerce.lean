import Test262DynamicFunctionState

/-! For a left-associated expression a+b+c, GetValue(b) precedes
conversion of a, and a+b is finished before GetValue(c). A bare
reference, in contrast, is only read at argument evaluation time. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DynamicFunction
open Objects.DynamicFunction

inductive Atom where
  | constant (v : Item)
  | name (x : String)
  deriving Repr, Lean.ToExpr

structure Argument where
  first : Atom
  rest : List Atom := []
  deriving Repr, Lean.ToExpr

def Atom.read (env : Environment) : Atom → Option Item
  | .constant v => some v
  | .name x => env.lookup x

def addition (s : Trace) (a b : Item) : Option (Step Trace Scalar Item) := do
  match ← toPrimitive s a with
  | (.abrupt e,t) => return (.abrupt e,t)
  | (.ok x,t) =>
    match ← toPrimitive t b with
    | (.abrupt e,u) => return (.abrupt e,u)
    | (.ok y,u) => return (.ok (.primitive (← plus x y)),u)

def combine (lookup : Trace → Environment) :
    Trace → Item → List Atom → Option (Step Trace Scalar Item)
  | s,a,[] => some (.ok a,s)
  | s,a,b::rest => do
    let rhs ← b.read (lookup s)
    match ← addition s a rhs with
    | (.abrupt e,t) => return (.abrupt e,t)
    | (.ok v,t) => combine lookup t v rest

def argument : ActionOf Argument Item := fun s a => do
  combine Trace.bindings s (← a.first.read s.bindings) a.rest

theorem captured (s : Trace) (x : String) (v : Item)
    (yes : s.bindings.lookup x = some v) :
    argument s ⟨.name x,[]⟩ = some (.ok v,s) := by
  unfold argument
  dsimp only [Atom.read]; rw [yes]; rfl

theorem first_effect {s : Trace} {x : String} {e : Scalar} {v : Item}
    (yes : s.bindings.lookup x = some v) (rest : List Atom) :
    argument s ⟨.constant (.custom (.raise e)),.name x::rest⟩ =
      some (.abrupt e,{s with calls := .raise e::s.calls}) := by
  change combine Trace.bindings s _ (.name x::rest) = _
  rw [combine,Atom.read,yes]
  rfl

def converted := prepare argument toText

theorem converted_iff {s xs out} :
    converted s xs = some out ↔ Prepared argument toText s xs out := prepare_iff

theorem before_body (s : Trace) (e : Scalar) (b : Method) :
    converted s [⟨.constant (.custom (.raise e)),[]⟩,⟨.constant (.custom b),[]⟩] =
      some (.abrupt e,{s with calls := .raise e::s.calls}) := rfl

end JsProof.Test262.DynamicFunction
