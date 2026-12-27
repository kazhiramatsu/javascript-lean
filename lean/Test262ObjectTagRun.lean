import Test262ObjectTagEval

/-!
Tag mutations and assertions use the same heap. Reject failed assignments
and deletes, unsupported operations and unrelated scripts. No exception
from argument evaluation can be confused with a tag read.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectTag
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (Brand)
open ObjectLineage (globalId objectParent functionParent)
open Tagging (Slots tagKey)
def matchesError (test : Bool) (h : World) : Objects.Completion V → Bool
  | .typeError => !test
  | .throwValue (.object i) =>
    test && (h.node i).any (fun o => decide (o.prototype = some testPrototype ∧ o.own (key "constructor") = none)) &&
      (h.node testPrototype).any fun p =>
        decide (p.own (key "constructor") = some (.data (.object testConstructor) true false true))
  | _ => false

def address (h : World) (e : Expr) : Option (ObjectId × World) := do
  let (.object i,t) ← evaluate h e | none
  guard (decide (link t i = .ordinary))
  return (i,t)

def phase (h : World) : Command → Option World
  | .declare false _ none => some h
  | .declare true x none => write h x .undef true
  | .declare isLet x (some expr) => do
    let (v,t) ← evaluate h expr
    write t x v isLet
  | .assign x rhs => do
    let (v,t) ← evaluate h rhs
    write t x v
  | .install base config attr => do
    let (i,t) ← address h base
    attr.write t i config
  | .put base rhs => do
    let (i,t) ← address h base
    let (v,u) ← evaluate t rhs
    let (.normal true,r) ← Objects.set call u i tagKey v (.object i) u.nodes.length | none
    return r
  | .remove base => do
    let (i,t) ← address h base
    let (.normal true,u) ← Properties.delete t i tagKey | none
    return u
  | .revoke x => revokeHandle h x
  | .same x y => do
    let (a,t) ← x.normal h
    let (b,u) ← y.normal t
    guard (Properties.same a b)
    return record u (.same a b)
  | .throws test action => do
    let (r,t) ← action.run h
    guard (matchesError test t r)
    return record t (.caught test)

def step (h : World) (c : Command) : Option World := do
  let t ← phase h c
  guard (decide (t.extra.invalid = false))
  return t

def process (next : World → Command → Option World) (h : World) : List Command → Option World
  | [] => some h
  | c::cs => do process next (← next h c) cs

def Program.run (p : Program) : Option World := do
  process step (← process prepare initial p.commands) p.commands

def Term.observes : Term → Bool
  | .invoke _ | .hasPrototype => true
  | _ => false

def Command.observes : Command → Bool
  | .same x y => x.observes || y.observes
  | .throws .. => true
  | _ => false

def Program.check (p : Program) :=
  p.commands.any Command.observes && p.run.isSome
end JsProof.Test262.ObjectTag
