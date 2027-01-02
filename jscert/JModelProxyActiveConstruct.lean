import JModelProxyActiveExecute

/-! The argument-list site in a reflective invocation is separate
from the array later supplied to a selected constructor trap.
The first site's density and every indexed read are established
before using the ordinary constructor equivalence. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyActive
open Objects (Heap ObjectId Key Outcome)
open Objects.Assign (indexKey)
open Objects.Proxies.Forward (Arguments listSite)
open Flow (Runs)
open Flow.Linear (machine effect runs_iff sequence effect_of_implements fetch)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain lift atomic)
open ProxyTransit (V Code named Select Selects Caller)
open ProxyCaller (get get_eq)
open ProxyCommit (Stage stage)
open Test262.ProxyForward (Memory trapId handlerId targetId resultId callId arrayProto links
  otherId outerId setup enabled unpackArgs beginCall selector)
open Test262.GeneratorMeta (num key)
open Test262.CallbackScripts (add)
variable {h u t : Memory} {src : Kind} {i : ObjectId} {v : V} {p : Script}
open Test262.ProxyForward (inert run)
open Objects.ArrayCallback.Dense (base)

def Input (src : Kind) :=
  if src.build && src.nested then
    ∃ id, listSite (setup src) arrayProto src.args = (id,beginCall src) ∧
      Arguments (setup src) arrayProto src.args id (beginCall src) ∧
      Objects.FunctionDispatch.Effects.Collected (base inert) (beginCall src) id
        src.args.length src.args (beginCall src)
  else beginCall src = setup src

theorem prepared (src : Kind) : Input src := by
  rw [Input,beginCall]
  cases src.build && src.nested with
  | false => rfl
  | true =>
    exact ⟨_,rfl,Objects.Proxies.Forward.arguments _ _ _ (small src),
      Objects.FunctionDispatch.DenseApply.collected inert
        ((setup src).node_allocate _) (small src)⟩

theorem constructed_eq (src : Kind) (ctor : src.build = true) :
    effect (execute src) (beginCall src) = run src := by
  unfold execute run
  dsimp only
  rw [ite_eq_left ctor,ite_eq_left ctor,build_eq]
  cases nest : src.nested with
  | false => rfl
  | true =>
    have subject : src.subject = .object otherId := by
      rw [Test262.ProxyForward.Source.subject,ctor,nest]; rfl
    have proxy : src.proxy = outerId := by
      rw [Test262.ProxyForward.Source.proxy,nest]; rfl
    have allocated : beginCall src = (listSite (setup src) arrayProto src.args).2 := by
      rw [beginCall,ctor,nest];rfl
    rw [subject,proxy,allocated]
    exact (Objects.Proxies.Forward.reflectConstruct (m:=config src) (fuel:=3)
      (eligible:=enabled) (i:=outerId) (n:=otherId)
      (h:=(listSite (setup src) arrayProto src.args).2)
      (id:=(listSite (setup src) arrayProto src.args).1)
      (proto:=arrayProto) inert rfl rfl
      ((setup src).node_allocate _) (small src)).symm

theorem execute_eq (src : Kind) : effect (execute src) (beginCall src) = run src := by
  cases ctor : src.build
  · exact caller_eq src ctor
  · exact constructed_eq src ctor

end JsProof.JSCert.Registered.ProxyActive
