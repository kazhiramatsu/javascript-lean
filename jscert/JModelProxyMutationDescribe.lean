import JModelProxyMutationEntry

/-! A reported descriptor and a positive definition are checked
against the post-trap target. Negative definitions need no second
access. The ordinary and active operations remain distinct. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyCommit
open Objects (Heap ObjectId Descriptor Key Outcome)
open Objects.Properties (Fields truthy)
open Objects.Proxies (honorsOwn honorsWrite checked)
open Objects.Proxies.Presence (keyValue)
open Objects.Proxies.Forward.Mutations (API)
open Flow (Runs)
open Flow.Linear (machine effect sequence runs_iff)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain lift atomic)
open ProxyTransit (V Code Select Selects Base Trap Directly Traps through through_iff)
variable {S A : Type} {h u t : Heap S} {api : API S} {i n : Nat}
  {k : Key} {v : V} {fields : Fields}
variable {m : Methods S}
open Objects.Integrity.Proxy (honorsDefine)
open Objects.Proxies.Forward.Mutations (ownTrap defineTrap)

def report (api : API S) (k : Key) : Trap S (Option Descriptor) :=
  fun f owner target => ordinary api target <|
    next (lift (fun h => api.report h f owner target k))
      (Flow.ProxyEffect.check target (fun o d => honorsOwn o k d))

def edit (api : API S) (k : Key) (fields : Fields) : Trap S Bool :=
  fun f owner target => ordinary api target <|
    next (lift (fun h => api.edit h f owner target k fields))
      (validate target (fun o => honorsDefine o k fields))

theorem report_iff (api : API S) (k) :
    Traps (report api k) (ownTrap api k) := by
  intro f owner target h out t
  dsimp only [report,ownTrap]
  rw [ordinary,Runs.read_iff,guard]
  by_cases eq : api.links h target = .ordinary
  · rw [ite_eq_left eq,ite_eq_left eq]
    exact chain (atomic (fun h => api.report h f owner target k))
      (Flow.ProxyEffect.check_iff target (fun o d => honorsOwn o k d))
  · rw [ite_eq_right eq,ite_eq_right eq]
    exact Implements.blocked _

theorem edit_iff (api : API S) (k fields) :
    Traps (edit api k fields) (defineTrap api k fields) := by
  intro f owner target h out t
  dsimp only [edit,defineTrap]
  rw [ordinary,Runs.read_iff,guard]
  by_cases eq : api.links h target = .ordinary
  · rw [ite_eq_left eq,ite_eq_left eq]
    refine chain (atomic (fun h => api.edit h f owner target k fields))
      (g := fun b h => do
        if !b then return (.normal false,h)
        let o ← h.node target
        checked (honorsDefine o k fields) h true) ?_
    intro b
    cases b <;> exact validate_iff target (fun o => honorsDefine o k fields) _
  · rw [ite_eq_right eq,ite_eq_right eq]
    exact Implements.blocked _

def own (api : API S) (m : Methods S) (n : Nat) (k : Key) : Base S (Option Descriptor) :=
  through api.links m.own (fun i => lift (fun h => Objects.Integrity.ordinary.own h i k))
    (report api k) n

def define (api : API S) (m : Methods S) (n : Nat) (k : Key) (fields : Fields) :
    Base S Bool :=
  through api.links m.define (fun i => lift (fun h => api.direct h i k fields))
    (edit api k fields) n

theorem own_iff (ok : Models m api) (n k i) :
    Implements machine (own api m n k i)
      (fun h => Objects.Proxies.Forward.Mutations.own api n k h i) :=
  through_iff (plain := fun h j => Objects.Integrity.ordinary.own h j k)
    ok.own (fun _ => atomic _) (report_iff api k) _ _ _

theorem define_iff (ok : Models m api) (n k fields i) :
    Implements machine (define api m n k fields i)
      (fun h => Objects.Proxies.Forward.Mutations.define api n k fields h i) :=
  through_iff (plain := fun h j => api.direct h j k fields)
    ok.define (fun _ => atomic _) (edit_iff api k fields) _ _ _

end JsProof.JSCert.Registered.ProxyCommit
