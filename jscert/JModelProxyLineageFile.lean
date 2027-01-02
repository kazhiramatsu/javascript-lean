import JModelProxyLineageInstall
import JModelProxyLineageEvent
import JModelSeries

/-! A single list of method traces suffices for all budgets at least
eight. The whole walk is also a VM trace at each such budget. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyHierarchy
open Objects (ObjectId)
open Test262.ProxyPrototype (Action World Event Response called)
open Test262.ProxyPrototype.LinkFlow (Code Finished)
open Test262.ProxyLineage (Prepared Walked prepare Verified)
open Test262.GeneratorMeta (flag)
open Flow.Linear (machine sequence)
open Flow (Runs)
variable {s t : World} {a : Prepared} {i goal n : Nat}
open Test262.ProxyPrototype.LinkFlow (walk walked)
open Test262.ProxyLineage (walk_iff)
variable {p : Script} {hops : List Hop} {out : Action}

theorem extend (path : Chain goal n s i out hops) (k : Nat) :
    Chain goal (n+k) s i out hops := by
  induction path with
  | abrupt call => rw [Nat.succ_add];exact .abrupt call
  | hit call => rw [Nat.succ_add];exact .hit call
  | stop call => rw [Nat.succ_add];exact .stop call
  | more call next _ ih => rw [Nat.succ_add];exact .more call next ih

def Completed (p : Script) (a : Prepared) (t : World) (steps : List Hop) :=
  steps.length ≤ 8 ∧ Marked steps (called a.proxy a.link .get) ∧
  ∀ n, Chain a.receiver (8+n) a.world a.proxy
        (.normal (flag p.expected),[called a.proxy a.link .get],t) steps ∧
    Finished (walk a.receiver (8+n) a.proxy) a.world
      (.normal (flag p.expected)) [called a.proxy a.link .get] t

theorem completed :
    (∃ steps, Completed p a t steps) ↔
    ∀ n, Walked a.receiver (8+n) a.world a.proxy
      (.normal (flag p.expected),[called a.proxy a.link .get],t) := by
  constructor
  · rintro ⟨steps,_,_,done⟩ n
    exact walk_iff.mp ((walked ..).trace.mp (done n).2)
  · intro proof
    obtain ⟨steps,path⟩ := chain.mp (proof 0)
    exact ⟨steps,budget path,marked path rfl,
      fun n => ⟨extend path n,(walked ..).trace.mpr (proof n).run⟩⟩

def Checked (p : Script) :=
  ∃ a t steps, Runs machine (setup p) {} a a.world ∧ Completed p a t steps

theorem checked (p : Script) : Verified p ↔ Checked p := by
  constructor
  · rintro ⟨a,t,entered,observed⟩
    obtain ⟨steps,done⟩ := (completed (a:=a) (p:=p)).mpr observed
    exact ⟨a,t,steps,setup_iff.mpr entered,done⟩
  · rintro ⟨a,t,steps,entered,proof⟩
    exact ⟨a,t,setup_iff.mp entered,completed.mp ⟨steps,proof⟩⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {initial : W}
    {src : String} {strict : Bool} :
    Test262.ProxyLineage.Pass strict src ↔
      Accepted sys initial Test262.ProxyLineage.lexAll Test262.ProxyLineage.parse
        strict src Checked :=
  Series.file checked

end JsProof.JSCert.Registered.ProxyHierarchy
