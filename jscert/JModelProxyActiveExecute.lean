import JModelProxyActiveRun

/-! Reflect.construct on the fresh dense array collects the exact
original argument list. Its newTarget is distinct from the proxy.
The method-call branch requires the prior lookup of call. -/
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
open Test262.ProxyForward (inert getThrough run)

abbrev config := Test262.ProxyForward.machine

def invoke (src : Kind) :=
  ProxyCaller.call (config src) (named "apply") (trap src) src.subject src.args 3 src.proxy

def method (src : Kind) : Code Record V :=
  (get src.proxy (key "call")).bind fun f =>
    if f = .object callId then invoke src else .blocked "missing call method"

def create (src : Kind) (nt : ObjectId) :=
  ProxyCaller.construct (config src) (named "construct") (trap src) src.args nt 3 src.proxy

def build (src : Kind) (nt : ObjectId) : Code Record V :=
  next (create src nt) (fun id => .done (.normal (.object id)))

def execute (src : Kind) :=
  if src.build then build src (if src.nested then otherId else src.proxy)
  else method src

theorem invoked (src h) :
    effect (invoke src) h =
      Objects.Proxies.Forward.call (config src) 3 h src.proxy src.subject src.args :=
  effect_of_implements (ProxyCaller.call_iff (m:=config src) (sel:=named "apply")
    (ProxyTransit.names _) (performs src) _ _ _ _) h

theorem method_eq (src : Kind) (h) :
    effect (method src) h = (do
      guard ((← getThrough h src.proxy (key "call")) = .object callId)
      Objects.Proxies.Forward.call (config src) 3 h src.proxy src.subject src.args) := by
  rw [method,sequence,get_eq]
  cases getThrough h src.proxy (key "call") with
  | none => rfl
  | some f =>
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
    rw [guard]
    by_cases eq : f = .object callId
    · rw [ite_eq_left eq,ite_eq_left eq]; exact invoked _ _
    · rw [ite_eq_right eq,ite_eq_right eq]; rfl

theorem build_eq (src : Kind) (nt h) :
    effect (build src nt) h =
      (Objects.Proxies.Forward.construct (config src) 3 h src.proxy src.args nt).map
        (Outcome.map Objects.Value.object) := by
  rw [build,next,sequence,create,effect_of_implements (ProxyCaller.construct_iff
    (m:=config src) (sel:=named "construct") (ProxyTransit.names _) (performs src) _ _ _ _)]
  cases Objects.Proxies.Forward.construct (config src) 3 h src.proxy src.args nt with
  | none => rfl
  | some pair => rcases pair with ⟨_|_|_,_⟩ <;> rfl

theorem small (src : Kind) : src.args.length ≤ Objects.Arrays.maxLength := by
  cases src <;> exact Nat.le_trans
    (show _ ≤ 2 from by first | exact Nat.zero_le _ | exact Nat.le_refl _) (by decide)

theorem caller_eq (src : Kind) (call : src.build = false) :
    effect (execute src) (beginCall src) = run src := by
  unfold run execute
  dsimp only
  have no : src.build ≠ true := by rw [call]; decide
  rw [ite_eq_right no,ite_eq_right no,method_eq]
  have enabled : Test262.ProxyForward.enabled (beginCall src) src.proxy = true := by
    unfold Test262.ProxyForward.Source.proxy
    cases src.nested <;> rfl
  rw [Objects.FunctionDispatch.run,enabled]
  rfl

end JsProof.JSCert.Registered.ProxyActive
