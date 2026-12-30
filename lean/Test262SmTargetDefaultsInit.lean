import Test262SmTargetDefaultsRealm

/-!
A missing or undefined actual parameter triggers evaluation in the callee environment. An explicit value bypasses the expression.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTargetDefaults
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Lexeme)
open AsyncSourceText (Token Stream Tokens take capture literal Definition stringify)
open GeneratorMeta (ascii unpack guarded repack V key flag num str fn hidden)
open FunctionNew (Store deny ordinary ordinaryFunction ordinaryPrototype)
open CallTarget (Frame getNewTarget)

def defaultValue (frame : Frame) (outer : List (Option Frame)) (v : V) : Option V :=
  match v with
  | .primitive .undef => getNewTarget (some frame :: outer)
  | other => some other

theorem missing (frame : Frame) (outer) : defaultValue frame outer .undef = some frame.value := rfl

theorem supplied (frame : Frame) (outer) (other : V) (present : other ≠ .undef) :
    defaultValue frame outer other = some other := by
  cases other with
  | primitive d =>
    cases d with
    | undef => exact False.elim (present rfl)
    | _ => rfl
  | _ => rfl

def bound (args : List V) := args.head?.getD Value.undef

def bindings (frame : Frame) (outer : List (Option Frame)) : Option (V × V) := do
  let actual ← defaultValue frame outer (bound frame.args.tail)
  pure (actual,bound frame.args)

def reference (f : Nat) (here : Bool) : V := if here then .object f else .undef

def activation (strict construct isSelf : Bool) (f i : Nat) :=
  let args := [reference f isSelf]
  if construct then CallTarget.enter f f args (some i)
  else CallTarget.call 0 strict f .absent args

def Passed (strict construct isSelf : Bool) (f i : Nat) (outer : List (Option Frame)) :=
  ∃ value, bindings (activation strict construct isSelf f i) outer = some (value,value)

theorem passed_iff (strict construct isSelf : Bool) (f i : Nat) (outer : List (Option Frame)) :
    Passed strict construct isSelf f i outer ↔ isSelf = construct := by
  cases construct <;> cases isSelf
  · exact ⟨fun _ => rfl,fun _ => ⟨.undef,rfl⟩⟩
  · constructor
    · rintro ⟨v,ok⟩
      change some (Value.undef,Value.object f) = some (v,v) at ok
      cases ok
    · intro h; cases h
  · constructor
    · rintro ⟨v,ok⟩
      change some (Value.object f,Value.undef) = some (v,v) at ok
      cases ok
    · intro h;cases h
  · exact ⟨fun _ => rfl,fun _ => ⟨.object f,rfl⟩⟩

abbrev receiver (proto : Nat) := FunctionNew.Base.fresh 0 (.object proto)
def Uses.ok (u : Uses) := u.newSelf && !u.callSelf

structure Pair (strict : Bool) (outer : List (Option Frame)) (x : Checked)
    (q : Uses) (proto f : Nat) (h t : Store) : Prop where
  code : Active h x.params.id 1 proto f
  newTarget : Passed strict true q.newSelf f h.nodes.length outer
  construction : FunctionNew.Base.Constructed deny FunctionNew.noop 0 f 1 h
    (.normal (.object h.nodes.length),t)
  next : t = (h.allocate (receiver proto)).2
  ordinary : Passed strict false q.callSelf f h.nodes.length outer

variable {strict : Bool} {outer : List (Option Frame)} {x : Checked} {q : Uses}
variable {proto f : Nat} {h t : Store}

theorem Pair.extended (ok : Pair strict outer x q proto f h t) : Extends h t := by
  rw [ok.next];exact extends_alloc _ _

theorem pair_iff (active : Active h x.params.id 1 proto f) :
    Uses.ok q = true ↔ ∃ t, Pair strict outer x q proto f h t := by
  rw [Uses.ok,Bool.and_eq_true_iff,Bool.not_eq_true']
  constructor
  · rintro ⟨a,b⟩
    exact ⟨_,⟨active,(passed_iff ..).mpr a,
      FunctionNew.Base.Constructed.entered (out:=(.normal .undef,(h.allocate (receiver proto)).2))
        active.prototype rfl rfl,rfl,(passed_iff ..).mpr b⟩⟩
  · rintro ⟨_,done⟩
    exact ⟨(passed_iff ..).mp done.newTarget,(passed_iff ..).mp done.ordinary⟩

end JsProof.Test262.SmTargetDefaults
