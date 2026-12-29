import Test262ModuleResourceExit

/-!
A restricted block environment with a stack of shadowed bindings.
The variable in each scope denotes the initializer value, including
undefined for an async nullish entry. Disposal drops one binding and
may suspend even when there is no invocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.ModuleResource
open Objects Objects.Resources

open Values

def blockMode : Resources.Kind → Mode
  | .sync => .sync
  | .async => .adapted

def NullExit (k : Resources.Kind) : Prop :=
  (∀ h : State Unit,
    select ops k (.primitive .null) h = some (.normal (emptyList k).head?,h) ∧
    select ops k .undef h = some (.normal (emptyList k).head?,h)) ∧
  match k with
  | .sync => emptyList k = []
  | .async =>
    next {todo := emptyList k} = .wait {todo := [],hasAwaited := true} ∧
    (∃ t, Queue.paused {} .undef .finish = some t ∧ Queue.Released t .undef) ∧
    next {todo := [],hasAwaited := true} = .done (.ok .undef)

theorem skipped (k) : NullExit k := by
  refine ⟨nullish k,?_⟩
  cases k with
  | sync => rfl
  | async => exact ⟨nullish_exit.2.1,Queue.immediate .undef,nullish_exit.2.2⟩

structure Frame where
  value : Objects.Value
  records : List Entry
  deriving Repr, DecidableEq

abbrev Env := List Frame

def bind (k : Resources.Kind) (v : Objects.Value) (s : Env) : Option Env := do
  let (.normal slot,_) ← select ops k v (literal .sync) | none
  return ⟨v,slot.toList⟩::s

def lookup (s : Env) := s.head?.map Frame.value

def pop (s : Env) (records : List Entry) : Option Env := do
  let frame::s := s | none
  guard (frame.records = records)
  return s

def blocks (k : Resources.Kind) (s : Env) : Option Env := do
  let outer ← bind k (.primitive .null) s
  let inner ← bind k .undef outer
  let after ← pop inner (emptyList k)
  guard (lookup after = some (.primitive .null))
  let inside ← bind k (.object 0) after
  guard (lookup inside = some (.object 0))
  let end_ ← pop inside [(blockMode k).entry]
  pop end_ (emptyList k)

theorem restores (k) (s : Env) : blocks k s = some s := by cases k <;> rfl

theorem shadows (k) (s : Env) :
    ∃ out inner,
      bind k (.primitive .null) s = some out ∧
      bind k .undef out = some inner ∧ lookup inner = some .undef ∧
      pop inner (emptyList k) = some out ∧ lookup out = some (.primitive .null) := by
  cases k <;> exact ⟨_,_,rfl,rfl,rfl,rfl,rfl⟩

inductive Scope.Runs : Scope → Prop where
  | bare : NullExit k → Runs (.bare k)
  | blocks : NullExit k → (∀ s, ModuleResource.blocks k s = some s) →
      (blockMode k).kind = k → (blockMode k).symbol = .sync →
      Exits (blockMode k) [] .undef → Runs (.blocks k)
  | returnsNumber : Exits .direct [] (.number (.ofNat n)) →
      reply false (.ok (.primitive (.number (.ofNat n)))) =
        .awaitValue (.ok (.primitive (.number (.ofNat n)))) → Runs (.returnsNumber n)

theorem Scope.total (s) : Scope.Runs s := by
  cases s with
  | bare k => exact .bare (skipped k)
  | blocks k =>
    exact .blocks (skipped k) (restores k) (by cases k <;> rfl)
      (by cases k <;> rfl) (exits _ _ _ (fun _ => ⟨rfl,rfl⟩))
  | returnsNumber n => exact .returnsNumber (exits _ _ _ (fun h => False.elim (h rfl))) rfl

end JsProof.Test262.ModuleResource
