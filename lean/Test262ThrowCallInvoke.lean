import Test262TryLoopStore
import Test262TryFinallyCall

/-!
An unqualified i denotes either the caller's global cell or a fresh parameter cell. The body increments that one cell, discards the old expression value, then returns a literal or the new value or falls through. The caller throws the ordinary call result in the resulting state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThrowCall
open TryLoop (Store Accurate)
open GeneratorMeta (unpack repack)
abbrev V := TryLoop.Value
abbrev Action := TryFlow.Action Store V

inductive Answer where
  | fall | constant (n : Int) | current
  deriving Lean.ToExpr

def after (s : Store) : Answer → Option (TryFlow.Result V)
  | .fall => pure (.normal none)
  | .constant n => pure (.returned (.integer n))
  | .current => do pure (.returned (← s.get .i))

def body (ret : Answer) : Action := fun s => do
  let (_,t) ← TryLoop.assign .i .inc 1 s
  let r ← after t ret
  pure (r,t)

def enter (arg : Option Int) (s : Store) :=
  match arg with | some n => s.put .i (.integer n) | none => s

def leave (arg : Option Int) (s t : Store) :=
  match arg with | some _ => s | none => t

def invoke (arg : Option Int) (ret : Answer) : Action := fun s => do
  let (.ok v,t) ← TryFlow.call .undef .undef (body ret) none none (enter arg s) | none
  pure (.thrown v,leave arg s t)

def Invoked (arg : Option Int) (ret : Answer) (s : Store) (v : V) (t : Store) :=
  ∃ inner, TryFlow.Called .undef .undef (body ret) none none (enter arg s) (.ok v) inner ∧
    t = leave arg s inner

theorem invoked_iff {arg ret s v t} : invoke arg ret s = some (.thrown v,t) ↔
    Invoked arg ret s v t := by
  constructor
  · intro ok
    obtain ⟨⟨status,inner⟩,ran,ok⟩ := unpack ok
    cases status with
    | error => cases ok
    | ok => cases ok;exact ⟨inner,TryFlow.call_iff.mp ran,rfl⟩
  · rintro ⟨inner,ran,rfl⟩
    exact repack (TryFlow.call_iff.mpr ran) rfl

theorem incremented {arg ret s v t} (hit : Invoked arg ret s v t) :
    ∃ n, (enter arg s).integer .i = some n ∧ Accurate n ∧ Accurate (n+1) ∧
    t = leave arg s ((enter arg s).put .i (.integer (n+1))) ∧
    (ret = .fall → v = .undef) ∧
    (∀ x, ret = .constant x → v = .integer x) ∧
    (ret = .current → v = .integer (n+1)) := by
  obtain ⟨u,⟨r,⟨⟨r₁,h⟩,_,ran,handled,done⟩,released⟩,rfl⟩ := hit
  obtain ⟨⟨_,w⟩,assigned,ran⟩ := unpack ran
  obtain ⟨n,read,ok⟩ := unpack assigned
  obtain ⟨_,valid,ok⟩ := unpack ok
  cases ok
  have accurate := TryLoop.operands (GeneratorMeta.guarded valid)
  obtain ⟨_,returned,ran⟩ := unpack ran
  cases ran
  cases handled
  cases done
  refine ⟨n,read,accurate.1,accurate.2.2.1,rfl,?_⟩
  cases ret with
  | fall => cases returned;cases released;exact ⟨fun _ => rfl,fun _ e => (nomatch e),fun e => (nomatch e)⟩
  | constant =>
    cases returned;cases released
    exact ⟨fun e => (nomatch e),fun _ e => (by cases e;rfl),fun e => (nomatch e)⟩
  | current =>
    rw [after,TryLoop.read_back] at returned
    cases returned;cases released;exact ⟨fun e => (nomatch e),fun _ e => (nomatch e),fun _ => rfl⟩

theorem shadow {arg ret s v t} (ok : Invoked (some arg) ret s v t) : t = s := by
  obtain ⟨_,_,eq⟩ := ok
  exact eq

theorem global_update {ret s v t} (ok : Invoked none ret s v t) :
    ∃ n, s.integer .i = some n ∧ t.get .i = some (.integer (n+1)) := by
  obtain ⟨n,hit,_,_,eq,_⟩ := incremented ok
  rw [eq]
  exact ⟨n,hit,TryLoop.read_back ..⟩

end JsProof.Test262.ThrowCall
