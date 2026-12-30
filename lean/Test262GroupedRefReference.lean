import Test262DeleteOrdinaryBinding

/-!
Parentheses propagate reference operands before delete or typeof decides whether a value is needed. The only free identifier is the fresh global x. Unsupported resolutions are refused.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GroupedRef
open JsProof.Values (Text)
open JsProof.Objects
open GeneratorMeta (V key flag str ascii)
open ObjectBox (World)
open AssignmentVariable (initial scope ctx)

inductive Ref where
  | missing
  | member
  deriving Repr, Lean.ToExpr

inductive Expression where
  | reference (r : Ref)
  | group (inner : Expression)
  deriving Repr, Lean.ToExpr

def Expression.operand : Expression → Ref
  | .reference r => r
  | .group e => e.operand

def nest : Nat → Expression → Expression
  | 0,e => e
  | n+1,e => .group (nest n e)

theorem preserves (depth : Nat) (e : Expression) : (nest depth e).operand = e.operand := by
  induction depth with
  | zero => rfl
  | succ _ ih => exact ih

def Ref.raw : Ref → DeleteOrdinary.Ref
  | .missing => .name "x"
  | .member => .member "object" (str "prop")

def dropRef (strict : Bool) (h : World) (e : Expression) :=
  e.operand.raw.run strict scope h

theorem deletes {strict : Bool} {h : World} {e : Expression} {out} (depth : Nat) :
    dropRef strict h (nest depth e) = some out ↔
    e.operand.raw.Deleted strict scope h out := by
  rw [dropRef,preserves]
  exact Deletion.run_iff

def unresolved (strict : Bool) (h : World) :=
  Objects.Compound.Env.resolve (ctx strict "x") h scope

def readType (strict : Bool) (h : World) (e : Expression) : Option (V × World) := do
  match e.operand with
  | .missing =>
    let (.normal none,t) ← unresolved strict h | none
    pure (str "undefined",t)
  | .member =>
    let (.normal v,t) ← AssignmentVariable.Target.get strict (.member "object" (str "prop")) h | none
    pure (ObjectBox.typeof t v,t)

theorem reads (strict h depth e) :
    readType strict h (nest depth e) = readType strict h e := by
  unfold readType
  rw [preserves]

theorem absent {h t : World} {strict : Bool}
    (res : Objects.Compound.Env.Resolves (ctx strict "x") h scope (.normal none,t)) (d : Nat) :
    readType strict h (nest d (.reference .missing)) = some (str "undefined",t) := by
  rw [reads]
  unfold readType unresolved
  rw [Objects.Compound.Env.resolve_iff.mpr res]
  rfl

theorem sloppy {h t : World}
    (res : Objects.Compound.Env.Resolves (ctx false "x") h scope (.normal none,t)) (d : Nat) :
    dropRef false h (nest d (.reference .missing)) = some (.normal true,t) := by
  rw [dropRef,preserves]
  exact DeleteOrdinary.unbound res

-- A strict unqualified delete is excluded by static semantics even if
-- the operand is parenthesized repeatedly. It is never a runtime throw.
theorem early_error (h : World) (depth) :
    dropRef true h (nest depth (.reference .missing)) = none := by
  rw [dropRef,preserves]
  rfl

theorem locked {h : World} {o : Object} {desc : Descriptor} {i : ObjectId}
    (found : Objects.Compound.Env.Resolves (ctx false "x") h scope
      (.normal (some (.object i false)),h))
    (node : h.node i = some o) (slot : o.own (key "x") = some desc)
    (fixed : desc.configurable = false) (depth) :
    dropRef false h (nest depth (.reference .missing)) = some (.normal false,h) := by
  rw [dropRef,preserves]
  exact (DeleteOrdinary.selected found).trans (Deletion.remove_iff.mpr (.locked node slot fixed))

end JsProof.Test262.GroupedRef
