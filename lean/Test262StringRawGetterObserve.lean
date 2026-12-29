import Test262StringRawGetterInstall

/-! The exception that satisfies assert.throws must arise from the
selected accessor. Reconstruct the ordinary String.raw derivation
from its stopping point instead of accepting a matching exception
from an earlier operation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.StringRawGetter
open Objects
open StringScripts (World proto)

def invocation (name : String) : JsProof.Test262.StringRaw.Call :=
  ⟨.direct (.plain (.name name)),[]⟩

def inspect (r : Ready) (name : String) (s : Slot) (want : StringCodes.Expected) :
    Option World := do
  let h ← JsProof.Test262.StringRaw.select r.heap
  let .object root ← h.extra.read name | none
  let u ← checkpoint h root r.owner r.fn s r.prior
  let t := (u.allocate (proto 6)).2
  if StringCodes.observe t (.thrown (.object u.nodes.length)) want then return t else none

def Inspected (r : Ready) (name : String) (s : Slot) (want : StringCodes.Expected)
    (t : World) :=
  ∃ h root u, JsProof.Test262.StringRaw.Selected r.heap h ∧
    h.extra.read name = some (.object root) ∧ Trigger h root r.owner r.fn s r.prior u ∧
    t = (u.allocate (proto 6)).2 ∧
    JsProof.Test262.StringRaw.Observed r.heap (invocation name) want t

theorem inspected (ok : inspect r name s want = some t) : Inspected r name s want t := by
  obtain ⟨h,method,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨v,arg,rest⟩ := Assign.bind_some_iff.mp rest
  cases v with
  | object root =>
    obtain ⟨u,found,done⟩ := Assign.bind_some_iff.mp rest
    dsimp only at done
    split at done
    next accepted =>
      cases done
      have fired := triggered found
      have called := JsProof.Test262.StringRaw.selected method
      obtain ⟨work,ran,room⟩ := Objects.StringRaw.invoke_iff.mp fired.runs
      refine ⟨h,root,u,called,arg,fired,rfl,.throwValue (.object u.nodes.length),
        ⟨h,.object root,h,[],h,work,called,.direct ?_,.nil,ran,room⟩,StringCodes.observed accepted⟩
      change (do return (← h.extra.read name,h)) = some (.object root,h)
      rw [arg]
      rfl
    next => cases done
  | _ => cases rest

end JsProof.Test262.StringRawGetter
