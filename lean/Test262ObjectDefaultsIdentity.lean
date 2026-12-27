import Test262ObjectDefaultsSyntax

/-!
Once installed, the receiver remains the global value of its var binding.
Known numeric updates cannot replace that object. Parameters remain able
to shadow the name inside the activation.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.ObjectDefaults
open Values
open Defaults (Item Input Initializer Formal Callee Call Action Post Globals
  Env Status Expected Event Bound Chosen Ran Delivered Launch Completes
  Started Checked splitBind actuals lookup)

def Keeps (name : String) (e : Env) : Prop :=
  Defaults.lookup name e.globals = some holder

theorem preserved_write {e : Env} {name x n} (live : Keeps name e)
    (number : e.read x = some (.value (.num n))) : Keeps name (e.write x (.num (n+1))) := by
  rw [Env.write]
  cases localVar : Defaults.lookup x e.locals with
  | some _ => exact live
  | none =>
    have distinct : name ≠ x := by
      intro same
      subst x
      unfold Keeps at live
      rw [Env.read,Env.cell,localVar,live] at number
      cases number
    change Defaults.lookup name ((x,Item.num (n+1))::e.globals) = some holder
    rw [Defaults.lookup,ite_eq_right distinct]
    exact live

theorem preserved_bump {e : Env} {name x result after}
    (bumped : e.bump x = some (result,after)) (live : Keeps name e) :
    Keeps name after := by
  rw [Env.bump] at bumped
  obtain ⟨v,input,bumped⟩ := splitBind bumped
  cases v with
  | raised => cases bumped; exact live
  | value item =>
    cases item with
    | num n =>
      change (if n < 9007199254740991 then
        some (Defaults.Status.value (Item.num (n+1)),e.write x (.num (n+1)))
        else none) = some (result,after) at bumped
      split at bumped
      · cases bumped; exact preserved_write live input
      · cases bumped
    | _ => cases bumped

theorem preserved_initializer {e : Env} {name result after} {init : Initializer}
    (ran : init.eval e = some (result,after)) (live : Keeps name e) :
    Keeps name after := by
  cases init with
  | increment => exact preserved_bump ran live
  | throwHarness => cases ran; exact live
  | atom input =>
    rw [Initializer.eval] at ran
    obtain ⟨_,_,ran⟩ := splitBind ran
    cases ran
    exact live

theorem preserved_choice {p e actual result after name}
    (chosen : Chosen p e actual result after) (live : Keeps name e) :
    Keeps name after := by
  cases chosen with
  | raw | provided => exact live
  | defaulted _ eval => exact preserved_initializer eval live

theorem preserved_formals {e ps args status after name}
    (bound : Bound e ps args status after) (live : Keeps name e) :
    Keeps name after := by
  induction bound with
  | done => exact live
  | stop first => exact preserved_choice first live
  | next first _ ih =>
    have held := preserved_choice first live
    exact ih held

theorem preserved_body {e ops events after name}
    (ran : Ran e ops events after) (live : Keeps name e) : Keeps name after := by
  induction ran with
  | done => exact live
  | asserted _ _ ih => exact ih live
  | bumped op _ ih => exact ih (preserved_bump op live)

def launchEnv : Launch → Env
  | .failed _ e | .entered e | .suspended e => e

theorem preserved_launch {p : Program} {launch} (started : Started p.core launch) :
    Keeps p.owner (launchEnv launch) := by
  obtain ⟨args,status,e,_,bound,rfl⟩ := started
  have kept := preserved_formals bound (name := p.owner) (installed_here p)
  cases status with
  | raised => exact kept
  | value result =>
    cases result
    rw [Defaults.dispatch]
    split <;> exact kept

theorem preserved_call {p : Program} {launch trace globals}
    (started : Started p.core launch) (done : Delivered p.core launch trace globals) :
    Defaults.lookup p.owner globals = some holder := by
  have kept := preserved_launch started
  cases done with
  | caught | paused => exact kept
  | ordinary _ _ body | resumed _ _ body => exact preserved_body body kept

theorem supplied_holder (p : Program) {before after : List Defaults.Input} {args}
    (evaluated : actuals p.installed (before ++ .localRef p.owner :: after) = some args) :
    ∃ first tail : List Item, first.length = before.length ∧ args = first ++ holder :: tail := by
  induction before generalizing args with
  | nil =>
    rw [List.nil_append,actuals,argument_read] at evaluated
    change (do
      let tail ← actuals p.installed after
      return holder :: tail) = some args at evaluated
    obtain ⟨rest,_,evaluated⟩ := splitBind evaluated
    cases evaluated
    exact ⟨[],rest,rfl,rfl⟩
  | cons item before ih =>
    rw [List.cons_append,actuals] at evaluated
    obtain ⟨v,_,evaluated⟩ := splitBind evaluated
    cases v with
    | raised => cases evaluated
    | value x =>
      obtain ⟨rest,done,evaluated⟩ := splitBind evaluated
      cases evaluated
      obtain ⟨first,tail,size,eq⟩ := ih done
      exact ⟨x::first,tail,congrArg Nat.succ size,congrArg (List.cons x) eq⟩
end JsProof.Test262.ObjectDefaults
