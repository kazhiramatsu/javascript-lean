import Test262AnnexPropertyPrepare

/-!
Publication through the ordinary prototype search and write rules. The assignment can either replace a present writable value or recreate a configurable property removed by the first helper. Successful assignment requires an actual normal true and an unchanged frame.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexProperty
open AnnexEval (V State Form Literal)
open AnnexOverwrite (Flags realm globalId)
open GeneratorMeta (key str repack unpack)
open AnnexEval (enter)

/-- The Set uses the Global Environment Record's binding object as
receiver even when the prior probe has removed the original binding. -/
def publish (flags : Flags) (form : Form) (s : State) : Option State := do
  let some .f := form.selected | none
  let e := enter s .undef
  let h := view e.state
  let (.normal true,t) ← Objects.set DescriptorScripts.invoke h globalId (key "f")
    e.localF self h.nodes.length | none
  project e.state t (some (flags.data e.localF))

structure Published (flags : Flags) (form : Form) (s t : State) : Prop where
  selected : form.selected = some .f
  written : ∃ u, Objects.Set DescriptorScripts.invoke (view (enter s .undef).state)
      globalId (key "f") (enter s .undef).localF self (view (enter s .undef).state).nodes.length
      (.normal true,u) ∧
    Projection (enter s .undef).state u (some (flags.data (enter s .undef).localF)) t

theorem publish_iff {flags form s t} :
    publish flags form s = some t ↔ Published flags form s t := by
  rw [publish,AnnexEval.selects]
  constructor
  · intro ok
    obtain ⟨⟨c,_⟩,run,ok⟩ := unpack ok
    cases c with
    | normal b =>
      cases b with
      | false => cases ok
      | true => exact ⟨AnnexEval.selects _,_,Objects.set_iff.mpr run,project_iff.mp ok⟩
    | _ => cases ok
  · intro ok
    obtain ⟨_,run,q⟩ := ok.written
    exact repack (Objects.set_iff.mp run) (project_iff.mpr q)

theorem Published.lookup {flags form s t} (ok : Published flags form s t) :
    bound t ∧ t.globals.own (key "f") = some (flags.data (enter s .undef).localF) ∧
    AnnexEval.get t .global .f = some (enter s .undef).localF ∧
    AnnexEval.invoke t (enter s .undef).localF = some .undef := by
  obtain ⟨_,_,out⟩ := ok.written
  exact ⟨out.global,out.slot,repack out.slot rfl,by rw [out.frame]; exact AnnexEval.newly_callable ..⟩

theorem Published.visible {flags form s t} (ok : Published flags form s t) :
    AnnexEval.evaluate t (enter s .undef).localF .functionType = some (str "function") :=
  AnnexBinding.recognizable ok.lookup.2.2.2

theorem identity {s : State} (fresh : s.functions = realm.functions) :
    (enter s .undef).localF = .object (globalId + 2) := by
  change (Objects.Value.object (s.functions.ordinary "f").1) = _
  rw [fresh]
  rfl

theorem Published.name {flags form s t} (ok : Published flags form s t)
    (fresh : s.functions = realm.functions) :
    ∃ o, t.functions.heap.node (globalId + 2) = some o ∧
      o.own (key "name") = some (.data (str "f") false false true) ∧
      o.prototype = some GeneratorMeta.functionProto := by
  obtain ⟨_,_,out⟩ := ok.written
  rw [out.frame]
  change ∃ o, (s.functions.ordinary "f").2.heap.node _ = some o ∧ _
  rw [fresh]
  exact ⟨_,rfl,rfl,rfl⟩

end JsProof.Test262.AnnexProperty
