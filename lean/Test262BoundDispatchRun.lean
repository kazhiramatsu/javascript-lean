import Test262BoundDispatchShadow

set_option backward.match.sparseCases false
namespace JsProof.Test262.BoundDispatch
open Objects
open BoundSurface (Store Extra Declaration)
open Values (Datum)

def anonymous (target name : String) : Declaration :=
  ⟨target,[],.anonymous,none,name,[]⟩

def here := Objects.Value.object BoundSurface.holder

def accepts : Expected → Option (Outcome Extra Objects.Value) → Bool
  | .normal,some (.normal _,_) | .typeError,some (.typeError,_) => true
  | _,_ => false

def check : Program → Bool
  | .discard target xs =>
    BoundSurface.callable (create (descriptor target "" xs) (receiver xs)) BoundSurface.wrapper
  | .relay target name k xs want =>
    accepts want (invoke (create (anonymous target name) here) (some k) xs)
  | .shadow target name xs ys want =>
    accepts want (invoke (after (descriptor target name xs) (receiver xs)) none ys)

def Verified : Program → Prop
  | .discard target xs => Created (descriptor target "" xs) (receiver xs)
      (create (descriptor target "" xs) (receiver xs))
  | .relay target name k xs want =>
    let d := anonymous target name
    let h := create d here
    Created d here h ∧
    Objects.Get BoundSurface.invoke h BoundSurface.wrapper k.key (.object BoundSurface.wrapper)
      6 (.typeError,h) ∧ invoke h (some k) xs = some (.typeError,h) ∧ want = .typeError
  | .shadow target name xs ys want =>
    let d := descriptor target name xs
    let self := receiver xs
    let t := after d self
    Created d self (create d self) ∧ Replaced d self ∧
      invoke t none ys = some (.normal .undef,t) ∧ want = .normal

theorem check_iff {p : Program} : check p = true ↔ Verified p := by
  cases p with
  | discard target xs =>
    exact ⟨fun _ => created _ _,fun ok => ok.2.2.1⟩
  | relay target name k xs want =>
    rw [check,restricted]
    constructor
    · intro yes
      refine ⟨created _ _,cause _ _ _,restricted _ _ _ _,?_⟩
      cases want <;> cases yes <;> rfl
    · intro ok
      rw [ok.2.2.2]
      rfl
  | shadow target name xs ys want =>
    rw [check,still_calls]
    constructor
    · intro yes
      refine ⟨created _ _,replaced _ _,still_calls _ _ _,?_⟩
      cases want <;> cases yes <;> rfl
    · intro ok
      rw [ok.2.2.2]
      rfl

theorem verified {p : Program} (accepted : check p = true) : Verified p := check_iff.mp accepted

end JsProof.Test262.BoundDispatch
