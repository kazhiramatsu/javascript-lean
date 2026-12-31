import Test262ArgumentIteratorFramesList

/-! A group succeeds only if iteration visits exactly the closures installed in order. On success all of them returned normally and any final indirect eval produced the expected string. -/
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

structure Group where
  args : Actuals
  bodies : List Body
  other : Option Eval
  deriving Lean.ToExpr

abbrev Program := List Group

def order (n : Nat) := decide (traversed n = some (references 2 n))

def probe (u : Bool) : Option Eval → Bool
  | none => true
  | some e => decide (eval u e = some true)

def run (g : Group) :=
  order g.bodies.length && (calls g.args g.bodies && probe g.args.unpack g.other)

def check : Program → Bool
  | [] => true
  | g::gs => run g && check gs

def Other (u : Bool) : Option Eval → Prop
  | none => True
  | some e => Evaluated u e

def Completed (g : Group) :=
  ∃ vs, Walked g.bodies.length vs ∧ Performed g.args 2 vs g.bodies ∧ Other g.args.unpack g.other

theorem probed {u e} (ok : probe u e = true) : Other u e := by
  cases e with
  | none => exact True.intro
  | some e => exact evaluated (of_decide_eq_true ok)

theorem completed {g} (ok : run g = true) : Completed g := by
  obtain ⟨a,r⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨b,c⟩ := Bool.and_eq_true_iff.mp r
  exact ⟨_,walked (of_decide_eq_true a),performed b 2,probed c⟩

inductive Verified : Program → Prop
  | empty : Verified []
  | more {g gs} : Completed g → Verified gs → Verified (g::gs)

theorem verified {p} (ok : check p = true) : Verified p := by
  induction p with
  | nil => exact .empty
  | cons _ _ ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact .more (completed a) (ih b)

theorem alias (u : Bool) (a b c x : Nat) :
    let m := seeded ⟨u,a,b,c⟩
    (change m (.second x) >>= fun t => Indexed.read (project t) t.id (Assign.indexKey 1)) =
      some (if u then num b else num x) := by
  cases u <;> rfl'

end JsProof.Test262.ArgumentIteratorFrames
