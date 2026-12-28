import Test262JumpLetTrace

/-!
The final count++ contributes its previous value to each empty continue. The inner shadowing declaration leaves the previous numeric variable in scope even on an abrupt exit. A pending continue to the enclosing label escapes the unlabelled while before any second body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpLet
open GeneratorMeta (V num)
open Values (Text)
open TryFlow (Result)

inductive Simple where
  | plain
  | named
  | viaWhile
  | innerBlock (value : Text)
  deriving Lean.ToExpr

def Simple.labels : Simple → List String
  | .plain | .innerBlock _ => []
  | .named | .viaWhile => ["label"]

def block (s : Frame) (text : Text) : ClassicForCells.Cell × TryFlow.Outcome Frame V :=
  (shadow s text,.next none none,s)

theorem restored (s : Frame) (text : Text) :
    (block s text).1.address ≠ s.cell.address ∧
    (block s text).1.leave = some (.normal (num s.index)) ∧
    (block s text).2 = (.next none none,s) :=
  ⟨(hide s text).1,(hide s text).2.2.1,rfl⟩

def post (label : Option String) (text : Option Text) : Action := fun s =>
  let t := s.bump 1
  let out := match text with
    | none => (Result.next label none,t)
    | some message => (block t message).2
  some (out.1.fill (num s.total),out.2)

def always : TryLoop.Loop Frame V :=
  ⟨fun _ => some true,TryLoop.adapt [] (post (some "label") none),some⟩

theorem crosses (s : Frame) :
    TryLoop.Trace always 1 true .undef s
      (.next (some "label") (some (num s.total)),s.bump 1) :=
  .done (.exit (e := .next (some "label") (some (num s.total))) rfl rfl rfl)

def Simple.action : Simple → Action
  | .plain => post none none
  | .named => post (some "label") none
  | .innerBlock text => post none (some text)
  | .viaWhile => always.run 1 true .undef

theorem simple (op : Simple) : Progress 1 op.labels op.action := by
  intro s prev
  cases op with
  | plain | innerBlock _ => exact ⟨.next none (some (num s.total)),_,rfl,rfl⟩
  | named => exact ⟨.next (some "label") (some (num s.total)),_,rfl,rfl⟩
  | viaWhile =>
    exact ⟨.next (some "label") (some (num s.total)),_,
      TryLoop.run_iff.mpr ⟨1,Nat.le_refl 1,crosses s⟩,rfl⟩

end JsProof.Test262.JumpLet
