import FlowClassProxyLinkExpr
import Test262ProxyLineage

/-! Reserve and assign the script names in order, install the
specific trap body, create the ordinary target, wrap it with the
registered handler, and resolve both final identifiers. -/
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
open Test262.ProxyPrototype.LinkFlow
open Flow.Linear (effect emit)
open Test262.ProxyLineage (body)
open Test262.ProxyCall (dataObject)

abbrev Script := Test262.ProxyLineage.Program

def setup (p : Script) : Code Prepared :=
  (reserve [p.receiver,p.handler,p.proxy]).bind fun _ =>
  (emit fun s : World => if p.array then s.emptyArray else s.object dataObject).bind fun value =>
  (assign false p.receiver value).bind fun _ =>
  (register [(.get,.method (body p))]).bind fun handler =>
  (assign false p.handler (.object handler)).bind fun _ =>
  (add dataObject).bind fun target =>
  (wrap (.existing p.handler) (.object target)).bind fun proxy =>
  (assign false p.proxy proxy).bind fun _ =>
  (idOf [] p.receiver).bind fun receiver =>
  (idOf [] p.proxy).bind fun id =>
  .read fun final => .done ⟨final,receiver,id,⟨target,handler⟩⟩

def Agrees (x : Code Prepared) (s : World) (out : Option Prepared) :=
  effect x s = out.map fun a => (a,a.world)

theorem command {x : Code Unit} {k : Unit → Code Prepared}
    {f : Option World} {g : World → Option Prepared}
    (act : effect x s = f.map Flow.Linear.Commands.receipt)
    (rest : ∀ u, Agrees (k ()) u (g u)) :
    Agrees (x.bind k) s (f >>= g) := by
  rw [Agrees,sequence,act]
  cases f with
  | none => rfl
  | some u => exact rest u

theorem pair {A : Type} {x : Code A} {k : A → Code Prepared}
    {f : Option (A × World)} {g : A × World → Option Prepared}
    (act : effect x s = f)
    (rest : ∀ v u, Agrees (k v) u (g (v,u))) :
    Agrees (x.bind k) s (f >>= g) := by
  rw [Agrees,sequence,act]
  cases f with
  | none => rfl
  | some r => exact rest r.1 r.2

theorem query {A : Type} {x : Code A} {k : A → Code Prepared}
    {f : Option A} {g : A → Option Prepared}
    (act : Flow.Linear.Query.Reads s x f)
    (rest : ∀ v, Agrees (k v) s (g v)) :
    Agrees (x.bind k) s (f >>= g) := by
  unfold Flow.Linear.Query.Reads at act
  rw [Agrees,sequence,act]
  cases f with
  | none => rfl
  | some v => exact rest v

end JsProof.JSCert.Registered.ProxyHierarchy
