import JModelJSONReadRun
import Test262JSONGetter
import Test262JSONTrap

/-!
Abrupt revivers in previously installed realms. The getter executes
only after installation and deletion of an earlier key. Proxy trap
failures remain tied to the recorded receiver, slot, count and cause.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONHookFile
open Test262 Objects
open AsyncMachine (Ends)
open IsolatedRead (demand)

def Getter (p : JSONGetter.Program) :=
  JSONReadRun.Live JSONGetter.live p.source JSONGetter.Phase.ready (JSONGetter.world p.target)
    (fun v h out => JSONHeap.Created h ∧ JSONGetter.Observed p v h out)

theorem getter_iff {p} : Getter p ↔ JSONGetter.Verified p := JSONReadRun.live

theorem interrupted {p} (ok : Getter p) :
    ∃ src i err s earlier obj, JSONReadRun.Actual JSONGetter.live p.source (.object i) src ∧
      Ends (JSONRevive.start (JSONGetter.world p.target src) 64 .es2025 0 (.object i))
        (JSONReviver.initial src JSONGetter.Phase.ready) (.throwValue (.object err)) s ∧
      s.extra = .called i earlier ∧ err+1 = s.nodes.length ∧ s.node i = some obj ∧
      obj.own (.string earlier) = none ∧
      obj.own (.string p.target) = some (.accessor (some 2) none true true) := by
  obtain ⟨root,h,out,_,read,ran,_,seen⟩ := ok
  cases seen with
  | error invoked id _ _ _ final gone accessor =>
    exact ⟨h,_,_,_,_,_,read,ran.2,invoked,id,final,gone,accessor⟩

theorem getter {W Q R : Type} (sys : Flow.System W Q R) (s : W) {strict : Bool} {src : String} :
    JSONGetter.Pass strict src ↔ Accepted sys s JSONGetter.lexAll JSONGetter.parse strict src Getter := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,getter_iff.mpr d⟩,
    fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,getter_iff.mp d⟩⟩

def Trap (p : JSONTrap.Program) := ∃ target,
  Ends (demand p.target.build) () target () ∧
  JSONReadRun.Live (JSONTrap.realm p.trap target) p.source {} (JSONTrap.world p)
    (JSONTrap.Observed p)

theorem trap_iff {p} : Trap p ↔ JSONTrap.Verified p := by
  refine exists_congr fun _ => and_congr ?_ JSONReadRun.live
  rw [IsolatedRead.trace,IsolatedRead.asked]

theorem counted {p} (ok : Trap p) :
    ∃ h i c s, Ends (JSONRevive.start (JSONTrap.world p h) 64 .es2025 0 (.object i))
        (JSONReviver.initial h {}) c s ∧ JSONTrap.Raised p s c ∧
      s.extra.failed = some p.trap ∧ s.extra.returns.isEmpty = false ∧
      (∀ n, p.count = some n → s.extra.returns.length = n) := by
  obtain ⟨_,_,_,_,_,_,_,walk,seen⟩ := ok
  cases seen with
  | stopped failed thrown count nonempty _ _ _ _ _ =>
    exact ⟨_,_,_,_,walk.2,thrown,failed,nonempty,count⟩

theorem trap {W Q R : Type} (sys : Flow.System W Q R) (s : W) {strict : Bool} {src : String} :
    JSONTrap.Pass strict src ↔ Accepted sys s JSONTrap.lexAll JSONTrap.parse strict src Trap := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,trap_iff.mpr d⟩,
    fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,trap_iff.mp d⟩⟩

end JsProof.JSCert.Registered.JSONHookFile
