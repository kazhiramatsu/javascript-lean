import JPreservationShapeResult
import JPreservationBranchTest
import JPreservationCatchCompose

/-!
Typed return slots cannot conceal a raw integer behind a Number.
This discharges the earlier sufficient condition on GetValue and catch
bindings for all value payloads, including every integral Number.
-/
namespace JsProof.JSCert.Typed.Invariant
open Concrete Total Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

theorem Catch.all_canonical (v : T) : Catch.Canonical v := by
  intro raw eq
  exact (Shape.canonical raw.property).symm.trans eq

namespace Window

variable {s c e v : T} {j : Judgment} {D : Judgment → Prop}

theorem reply_typed (atStart : command j = .run s c (.request .t_value) e) :
    Has (.reply .t_value) (produced j) := by
  cases j with
  | spec _ _ _ o =>
    cases atStart
    exact o.property
  | _ => cases atStart

theorem Fetch.exact_all (f : Fetch s c e v) (hs : StateOK s) (hc : Context s c)
    (atStart : command j = .run s c (.request .t_value) e) (h : Trace j) :
    InputOK j ∧ OutputOK j ∧ produced j = answer s v := by
  obtain ⟨input,ok,got⟩ := f.normalized hs hc atStart h
  have res := Shape.exact_answer (reply_typed atStart) got
  have reply : Reply .t_value (produced j) :=
    res.symm ▸ Reply.returned hs (.value (f.value hc))
  refine ⟨input,?_,res⟩
  cases j <;> cases atStart
  exact ⟨ok,reply⟩

theorem Fetch.characterize_all {st : St} {cx : Ctx} (f : Fetch st.val cx.val e v)
    (hs : StateOK st.val) (hc : Context st.val cx.val)
    (start : command j = .run st.val cx.val (.request .t_value) e) (bridge : Projects D) :
    D j ↔ produced j = answer st.val v := by
  constructor
  · exact fun h => (f.exact_all hs hc start (bridge.trace h)).2.2
  · intro out
    obtain ⟨_,cmd,result,both⟩ := f.exists_exact hs hc
    have eq := judgment_ext (cmd.trans start.symm) (result.trans out.symm)
    exact eq ▸ bridge.accept both

theorem Fetch.total {st : St} {cx : Ctx} (f : Fetch st.val cx.val e v)
    (hs : StateOK st.val) (hc : Context st.val cx.val) (bridge : Projects D) :
    ∃ j, command j = .run st.val cx.val (.request .t_value) e ∧ D j ∧
      InputOK j ∧ OutputOK j ∧ produced j = answer st.val v ∧
      ∀ j', command j' = command j → D j' → j' = j := by
  obtain ⟨j,start,expected,w⟩ := f.exists_exact hs hc
  have d := bridge.accept w
  obtain ⟨entered,exit,_⟩ := f.exact_all hs hc start (bridge.trace d)
  refine ⟨j,start,d,entered,exit,expected,?_⟩
  intro j' same h
  have got := (f.characterize_all hs hc (same.trans start) bridge).mp h
  exact judgment_ext same (got.trans expected.symm)

end Window
end JsProof.JSCert.Typed.Invariant
