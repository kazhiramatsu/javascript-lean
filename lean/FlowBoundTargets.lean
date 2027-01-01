import FlowBoundChain
import Test262BoundNewTarget

/-! Replaying direct and reflective bound construction. The script
checks the saved newTarget and the prototype of the allocated object on
the very same heap. The comparison keeps all original readiness checks. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.BoundTargets
open BoundNewTarget

abbrev Input := BoundNewTarget.Code

def Executes (c : Input) (h : BoundNewTarget.Store) (i : Nat) (t : BoundNewTarget.Store) :=
  Flow.VM.Trace (Flow.BoundMethods.forward base Objects.BoundForward.Chain.empty build)
    (Flow.VM.start (Flow.BoundMethods.create base c.invokeDepth [] (base+c.supplied)) h)
    (Flow.VM.start (.done (.normal i)) t)

def Accepted (c : Input) : Prop :=
  c.checked = true ∧ ∃ h i t, Ready c h ∧ Executes c h i t ∧
    t.extra = some (base+c.observed) ∧
    route c.invokeDepth c.supplied = base+c.observed ∧
    (∃ u, Objects.ConstructorRealm.Created (ops h) (base+c.observed) h (.normal i,u) ∧
      t = recordTarget u (base+c.observed)) ∧
    ∃ o proto, t.node i = some o ∧ o.prototype = some proto ∧
      BoundNewTarget.Reference t proto c.expectedOwner

variable {c : Input} {h t : BoundNewTarget.Store} {i : Nat}

theorem target_iff :
    Executes c h i t ↔ Objects.BoundForward.Chain.invoke base
      Objects.BoundForward.Chain.empty build c.invokeDepth h [] (base+c.supplied) =
        some (.normal i,t) :=
  Flow.BoundMethods.routed_trace

theorem records (ran : Executes c h i t) :
    t.extra = some (route c.invokeDepth c.supplied) ∧
      ∃ u, Objects.ConstructorRealm.Created (ops h) (route c.invokeDepth c.supplied) h (.normal i,u) ∧
        t = recordTarget u (route c.invokeDepth c.supplied) :=
  captured (target_iff.mp ran)

theorem accepted_iff : Accepted c ↔ BoundNewTarget.Verified c :=
  and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => and_congr_right fun _ => and_congr target_iff Iff.rfl

def Pass (helper strict : Bool) (src : String) :=
  helper = false ∧ ∃ ts c, LexedWith lexAll strict src ts ∧
    reader (ts.map Lex.Token.kind) = some c ∧ Accepted c

theorem pass_iff {helper strict src} : Pass helper strict src ↔ BoundNewTarget.Pass helper strict src :=
  and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => accepted_iff

end JsProof.Test262.BoundTargets
