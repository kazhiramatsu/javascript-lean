import Test262SmTargetCallRounds

/-!
A bound exotic function ignores the call receiver and replaces its own newTarget with its target. Foreign newTarget identities survive. The first formal and [[NewTarget]] are read from the selected activation, independently of the vector length. Successful fallthrough returns the new receiver only for construction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTargetCall
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

open SmSuperDispatch (number)

abbrev binding : BoundForward.Binding := ⟨function,.undef,[]⟩

def Routed (h : Store) (xs : List V) :=
  (∀ call : BoundForward.Call Unit, ∀ receiver,
    binding.invoke call h receiver xs = call h function .undef xs) ∧
  (∀ create : BoundForward.Build Unit,
    binding.construct wrapper .ordinary create h xs wrapper = create h function xs function) ∧
  ∀ create : BoundForward.Build Unit, ∀ n, n ≠ wrapper →
    binding.construct wrapper .ordinary create h xs n = create h function xs n

theorem routed (h : Store) (xs : List V) : Routed h xs :=
  ⟨fun _ _ => rfl,fun create => BoundForward.self binding wrapper .ordinary .ordinary create h xs,
    fun create _ ne => BoundForward.foreign binding .ordinary .ordinary create h xs ne⟩

abbrev cell := FunctionNew.Base.fresh 0 (.object proto)
def current (strict constructing : Bool) (xs : List V) (i : Nat) :=
  if constructing then CallTarget.enter function function xs (some i)
  else CallTarget.call world strict function .absent xs

theorem exact_target (strict constructing : Bool) (xs : List V) (i : Nat) :
    let frame := current strict constructing xs i
    frame.callee = function ∧ frame.args = xs ∧ frame.value = expected constructing ∧
    frame.receiver = some (if constructing then .object i else
      AsyncActivation.bindThis world strict .absent) := by
  cases constructing <;> exact ⟨rfl,rfl,rfl,rfl⟩

def step (constructing : Bool) (h : Store) :=
  if constructing then (h.allocate cell).2 else h

def result (constructing : Bool) (h : Store) : V :=
  if constructing then .object h.nodes.length else .undef

structure Action (strict : Bool) (m : Mode) (constructing : Bool) (xs : List V)
    (h t : Store) : Prop where
  active : Active h
  route : m = .bound → Routed h xs
  entered : constructing = true →
    FunctionNew.Base.Constructed deny FunctionNew.noop 0 function 1 h
      (.normal (.object h.nodes.length),t)
  returns : t = step constructing h
  target : ∀ outer, CallTarget.getNewTarget
    (some (current strict constructing xs h.nodes.length)::outer) = some (expected constructing)

theorem action (strict : Bool) (m : Mode) (constructing : Bool) (xs : List V) {h} (ok : Active h) :
    Action strict m constructing xs h (step constructing h) := by
  refine ⟨ok,fun _ => routed ..,?_,rfl,fun _ => congrArg some (exact_target ..).2.2.1⟩
  intro yes
  cases yes
  exact FunctionNew.Base.Constructed.entered (out:=(.normal .undef,(h.allocate cell).2)) ok.read rfl rfl

theorem Action.allocated {strict m xs h t} (done : Action strict m true xs h t) :
    h.node h.nodes.length = none ∧ t.node h.nodes.length = some cell ∧
      result true h = .object h.nodes.length := by
  rw [done.returns]
  exact ⟨h.allocate_fresh cell,h.node_allocate cell,rfl⟩

theorem Action.preserves {strict m con xs h t} (done : Action strict m con xs h t) :
    Active t ∧ (∀ i o, h.node i = some o → t.node i = some o) ∧
    t.nodes.length = h.nodes.length + (if con then 1 else 0) := by
  rw [done.returns]
  cases con with
  | false => exact ⟨done.active,fun _ _ a => a,rfl⟩
  | true =>
    refine ⟨done.active.kept _,fun _ _ old => Heap.allocate_preserves old _,?_⟩
    change (h.nodes ++ [cell]).length = h.nodes.length+1
    rw [List.length_append];rfl

end JsProof.Test262.SmTargetCall
