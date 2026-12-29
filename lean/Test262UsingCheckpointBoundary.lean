import Test262UsingScopeCell
import Test262AsyncPromise

/-!
Only an evaluated await-using declaration contributes a resource. A break of the surrounding label reaches disposal with an empty list. Preserve the label when leaving the block, then handle the matching break.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingCheckpoint
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
inductive Exit where
  | fall
  | jump (label : String)
  deriving Repr, DecidableEq

def resolve : Exit → Option Unit
  | .jump label => if label = "outer" then some () else none
  | .fall => some ()

def resource : UsingScope.Program := ⟨.procedure,true,true,.simple false⟩

def leaveBlock {S : Type} (l : Resources.Lookup S) (h : Resources.State S) (exit : Exit) :
    Option (Exit × List Resources.Entry × Resources.State S) := do
  match exit with
  | .jump _ => return (exit,[],h)
  | .fall =>
    let (list,h) ← UsingScope.records resource l h
    return (exit,list,h)

theorem abrupt {S : Type} (l : Resources.Lookup S) (h : Resources.State S) (label : String) :
    leaveBlock l h (.jump label) = some (.jump label,[],h) ∧
    (∀ r, Resources.next ⟨[],r,false,false⟩ = .done r) ∧
    (resolve (.jump label) = some () ↔ label = "outer") := by
  refine ⟨rfl,Resources.no_await,?_⟩
  by_cases hl : label = "outer"
  · rw [resolve,ite_eq_left hl];exact ⟨fun _ => hl,fun _ => rfl⟩
  · rw [resolve,ite_eq_right hl]
    exact ⟨(fun bad => by cases bad), fun e => (hl e).elim⟩

theorem reached {S : Type} (l : Resources.Lookup S) (h : Resources.State S) :
    leaveBlock l h .fall = some (.fall,[.awaitOnly],h) ∧
    ∀ r, let c : Resources.Cursor := ⟨[],r,false,true⟩
         Resources.next ⟨[.awaitOnly],r,false,false⟩ = .wait c ∧
         Resources.next c = .done r :=
  ⟨repack (UsingScope.registered ..) rfl,Resources.exactly_one 0⟩

structure Program where
  early : Bool
  expected : List Bool
  deriving Repr, Lean.ToExpr

def Program.exit (p : Program) := if p.early then Exit.jump "outer" else Exit.fall

def entries (e : Exit) : List Resources.Entry :=
  match e with
  | .fall => [.awaitOnly]
  | .jump _ => []

theorem balanced (e : Exit) {S : Type} (l : Resources.Lookup S) (h : Resources.State S) :
    leaveBlock l h e = some (e,entries e,h) := by
  cases e
  · exact (reached ..).1
  · exact (abrupt ..).1

end JsProof.Test262.UsingCheckpoint
