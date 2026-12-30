import Test262ShadowEffectsRun

/-!
The function returned by a curried call keeps its own captured operand.
The callback order and cell update are established for arbitrary values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowEffects
open JsProof.Values
open GlobalVisibility (ascii)
open ShadowCall (Realm World Val Fn End Completion Call Executor Stable Extends
  transfer Transferred invoke Applies invoke_iff)

def blue (c : Body) : F := .closure 0 0 c
def target (c : Body) : F := .closure 1 1 c
def red (c : Body) : F := .wrapped 0 2 (target c)
def initial (s : Cells := {}) : W := ⟨3,s⟩

theorem prepared (s : Cells) (c : Body) :
    Transferred 0 0 ⟨2,s⟩ (.fn (target c)) (.normal (.fn (red c)),initial s) :=
  .wrapped

theorem scope (x b : Datum) (n : Nat) :
    Applies run (n+4) (initial {red:=b}) (red (.invokeThenRead x)) .undef [.fn (blue .write)]
      (.normal (.data b),⟨4,⟨x,b,[0,1]⟩⟩) := invoke_iff.mp rfl

theorem separation (s : Text) (n : Nat) :
    let f := red (.inspect s)
    let arg := Val.fn (blue .add)
    let w := initial {}
    let args : List V := [.fn (.wrapped 1 3 (blue .add)), .fn (.wrapped 1 4 (blue .add)),
      .fn (.wrapped 1 5 f)]
    xValue (target (.inspect s)) = .text s ∧ xValue f = .undef ∧
      ShadowCall.Sent 0 1 w [arg,arg,.fn f] (.normal args,⟨6,{}⟩) ∧
      Applies run (n+2) w f .undef [arg,arg,.fn f]
        (.normal (.data (.flag true)),⟨6,{calls:=[1]}⟩) :=
  ⟨rfl,rfl,ShadowCall.transmit_iff.mp rfl,invoke_iff.mp rfl⟩

def formula (a b c : Datum) : Option Datum := do
  compute .times (← compute .plus a b) c

def Formula (a b c out : Datum) :=
  ∃ z, Correct .plus a b z ∧ Correct .times z c out ∧
    Applies run 4 (initial {}) (red .invokeThenMultiply) .undef
      [.fn (blue .add),.data a,.data b,.data c]
      (.normal (.data out),⟨4,{calls:=[0,1]}⟩)

theorem formula_correct (ok : formula a b c = some out) :
    Formula a b c out := by
  rw [formula] at ok
  obtain ⟨z,first,second⟩ := Objects.Assign.bind_some_iff.mp ok
  refine ⟨z,exact_result first,exact_result second,invoke_iff.mp ?_⟩
  change Option.map (ShadowCall.returning 0)
    (product (invoke run 2) ⟨4,{calls:=[1]}⟩ (.wrapped 1 3 (blue .add)) a b c) = some _
  have h : invoke run 2 ⟨4,{calls:=[1]}⟩ (.wrapped 1 3 (blue .add)) .undef [.data a,.data b] =
      some (.normal (.data z),⟨4,{calls:=[0,1]}⟩) := by
    change Option.map _ ((compute .plus a b).map _) = some _
    rw [first];rfl
  rw [product,h]
  change Option.map _ ((compute .times z c).map _) = some _
  rw [second];rfl

def factory : F := .wrapped 0 1 (.closure 1 0 .curry)
def saved (x : Datum) (k : Nat) : F := .wrapped 0 (k+1) (.closure 1 k (.product x))

theorem fresh_capture (x : Datum) (w : W) (n : Nat) :
    Applies run (n+2) w factory .undef [.data x]
      (.normal (.fn (saved x w.next)),(record w 1).fresh.fresh) :=
  invoke_iff.mp rfl

theorem calculated (w : W) (k : Nat) (h : compute .times x y = some d) :
    Applies run 2 w (saved x k) .undef [.data y] (.normal (.data d),record w 1) := by
  apply invoke_iff.mp
  change Option.map _ ((compute .times x y).map _) = some _
  rw [h];rfl

end JsProof.Test262.ShadowEffects
