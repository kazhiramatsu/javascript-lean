import Test262IntlPlainNumberInput
import ObjectIntlPlainNumberCall

/-!
Literal conversion, bound receiver dispatch and ordered assertion
effects. The two branches use disjoint numerical and decimal input rules.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPlainNumber
open Values Objects


open Intl Intl.PlainNumber
set_option exponentiation.threshold 4096

def compute (p : Plan) (l : Literal) := literal l >>= render english p

structure Output (p : Plan) (w : Frame) (f : Nat) (l : Literal) (s : Text) : Prop where
  call : ∃ x, FromLiteral l x ∧ invoke w f x = some s ∧ FormatOf english p x s

theorem output {p i f a w l s} (cache : CallsOn p i f a w)
    (ok : compute p l = some s) : Output p w f l s := by
  obtain ⟨x,origin,result⟩ := Assign.bind_some_iff.mp ok
  have ret := (cache.returns x).trans result
  exact ⟨x,converted origin,ret,cache.correct _ _ ret⟩

def distinct (p : Plan) (z : Contrast) :=
  match compute p z.left,compute p z.right with
  | some x,some y => decide (x ≠ y)
  | _,_ => false

def Different (p : Plan) (w : Frame) (f : Nat) (z : Contrast) :=
  ∃ x y, Output p w f z.left x ∧ Output p w f z.right y ∧ x ≠ y

theorem contrasted {p i f a w z} (cache : CallsOn p i f a w)
    (ok : distinct p z = true) : Different p w f z := by
  unfold distinct at ok
  split at ok
  next x y left right =>
    exact ⟨x,y,output cache left,output cache right,of_decide_eq_true ok⟩
  next => cases ok

def agrees (row : Text × Text) :=
  decide ((Round.parse row.1 >>= render english .precise) = some row.2)

def Accurate (w : Frame) (f : Nat) (row : Text × Text) :=
  ∃ x, Round.Exact row.1 x ∧ invoke w f x = some row.2 ∧ FormatOf english .precise x row.2

theorem accurate {i f a w row} (cache : CallsOn .precise i f a w)
    (ok : agrees row = true) : Accurate w f row := by
  obtain ⟨x,origin,result⟩ := Assign.bind_some_iff.mp (of_decide_eq_true ok)
  have ret := (cache.returns x).trans result
  exact ⟨x,Round.parsed origin,ret,cache.correct _ _ ret⟩

end JsProof.Test262.IntlPlainNumber
