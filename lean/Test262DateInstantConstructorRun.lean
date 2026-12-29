import Test262DateInstantRealm

/-!
The helper and the new-expression both observe the same method. The
second access is inherited from a freshly constructed Date instance.
The checked new expression has zero arguments. No Date computation in
the method body is reached when the constructor gate fails.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.DateInstantConstructor
open Objects Objects.Dates
open DateInstantProperty (method methods)
open DateInstantRealm

structure Program where
  expected : Bool
  millis : Nat
  typeError : Bool
  deriving Repr, Lean.ToExpr

def Program.initial (p : Program) : Dates.Input := .millis (Int.ofNat p.millis)

def check (p : Program) :=
  !p.expected && p.typeError && exact (Int.ofNat p.millis)

def attempt : Constructors.Attempt := ⟨none,.function,path,[],none⟩

structure Executed (p : Program) (w : W) : Prop where
  captured : Captured w
  probe : Constructors.PassedProbe methods .sameValue path
  result : Constructors.HelperReturns (.method method) p.expected
  blocked : ¬ Constructors.Constructible (.method method)
  typeError : p.typeError = true
  exception : ∃ e i t u, Construct p.initial e ∧ DateRealm.Created realm w e i t ∧
    Bound t i ∧ Constructors.EvaluateNew methods .posZero attempt 0 .typeError 0 ∧
    DateRealm.Caught realm t u ∧ w.extendsHeap u

def Verified (p : Program) :=
  ∀ w, Ready w → Executed p w

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨⟨probe,actual⟩,safe⟩ := ok
  intro w a
  refine ⟨a.capture,⟨method,false,rfl,Constructors.helper_false _,Constructors.Probe.asserts_false .sameValue⟩,
    by rw [probe]; exact Constructors.helper_false _,Constructors.method_not_constructor _,
    actual,?_⟩
  have init : p.initial.eval = some (Epoch.clip (Int.ofNat p.millis)) := by
    rw [Program.initial,Dates.Input.eval,safe,ite_eq_left rfl]
  obtain ⟨start,valid⟩ := construct init
  obtain ⟨i,t,obj⟩ := DateRealm.create a.base valid
  have h := a.keep obj.extendsOld
  obtain ⟨u,caught,ext⟩ := DateRealm.caught h.base
  exact ⟨_,i,t,u,start,obj,h.bound obj.holds,Constructors.Attempt.run
    (a := attempt) (table := methods) rfl .posZero 0,caught,World.append obj.extendsOld ext⟩

end JsProof.Test262.DateInstantConstructor
