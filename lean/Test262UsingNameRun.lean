import Test262UsingNameCreate
import Test262UsingNameProbe

/-!
Re-use the heap after deletion for disposal. The helper can delete name but cannot invalidate the already captured methods. For classes all static methods are own properties. Other forms inherit the installed Function.prototype method and use the async fallback when required.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingName
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourcePromise (World)
open ResourceStack (Family gate)
open ResourceEffect (Env Frame)
open Resources (Entry Invocation)

open UsingRun (Ticket)

def stack (xs : List Bound) := xs.reverse.map Bound.ticket

def run (p : Program) : Option World := do
  let f ← prepare p
  let (xs,t) ← enter p.form.bindings f
  let h ← probe p t xs
  let out ← UsingRun.dispose t.env (UsingOrder.hint p.async) (stack xs) (.ok .undef) h
  let .ok .undef := out.1 | none
  return out.2

def Executed (p : Program) (out : World) : Prop :=
  ∃ f xs t h, Prepared p f ∧ Entered p.form.bindings f xs t ∧
    xs.length = p.form.bindings.length ∧ Probed p t xs h ∧
    UsingRun.Disposed t.env (UsingOrder.hint p.async) (stack xs) (.ok .undef) h
      ((stack xs).map Ticket.call) (.ok .undef,out)

theorem executed {p out} (ok : run p = some out) : Executed p out := by
  obtain ⟨f,ready,rest⟩ := unpack ok
  obtain ⟨⟨xs,t⟩,created,rest⟩ := unpack rest
  obtain ⟨h,seen,rest⟩ := unpack rest
  obtain ⟨⟨r,u⟩,go,last⟩ := unpack rest
  cases r with
  | error => cases last
  | ok v =>
    cases v with
    | primitive d =>
      cases d <;> cases last
      exact ⟨f,xs,t,h,prepared ready,entered created,(entered created).count,probed seen,
        UsingRun.disposed go⟩
    | _ => cases last

def verify (helpers : Bool) (p : Program) : Bool :=
  decide (p.async = helpers) && (run p).any (UsingOrder.success p.async)

def Passed (helpers : Bool) (p : Program) : Prop :=
  p.async = helpers ∧ ∃ h, Executed p h ∧ UsingOrder.Succeeded p.async h

theorem verified {helpers p} (ok : verify helpers p = true) : Passed helpers p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨same,check⟩ := ok
  cases r : run p with
  | none => rw [r] at check; cases check
  | some h =>
    rw [r] at check
    exact ⟨same,h,executed r,UsingOrder.succeeded check⟩
end JsProof.Test262.UsingName
