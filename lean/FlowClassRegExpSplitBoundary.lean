import FlowClassRegExpSplitProgram

/-! A boundary on Program data only. The parser requires a distinct
    declaration for the receiver and a nonempty history. Reusing a
    splitter as the receiver exposes the inherited Object constructor. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSplitDynamic.SplitFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving changed)
open Flow.Linear.Commands (receipt)
open StringScripts (World State proto)
open StringScripts.StringFlow (V Code OutcomeCode fire fires allocate raise)
open RegExpClosures (write localVar read_back)
open RegExpMatch.AccessFlow (path path_effect resolves)
open Values (Text Datum)

private def inert : Machine := ⟨none,none,⟨[],.raise⟩⟩

def inheritedSample : Program :=
  ⟨[("x",.machine inert)],"x",.fresh inert,[]⟩

private def newId := initial.heap.nodes.length

theorem inherited_constructor : Verified inheritedSample ∧ check inheritedSample = false := by
  refine ⟨?_,rfl⟩
  let x := (load initial inheritedSample.declarations).getD initial
  have loaded_x : load initial inheritedSample.declarations = some x := by rfl
  let installed := RegExpSplitSite.install newId RegExpItems.objId x.heap
  have ok : installed.isSome = true := by rfl
  cases hit : installed with
  | none => rw [hit] at ok; cases ok
  | some pair =>
    obtain ⟨fn,t⟩ := pair
    obtain ⟨path,u,built,put⟩ := RegExpSplitSite.installed hit
    exact ⟨x,⟨newId,fn,⟨inert,none⟩⟩,t,t,loaded loaded_x,
      ⟨rfl,rfl,_,u,path,built,put⟩,.nil⟩

theorem inherited_trace :
    Complete inheritedSample ∧ ¬ ∃ h, Trace inheritedSample h :=
  ⟨complete_iff.mpr inherited_constructor.1,fun no => by
    have hit := check_iff.mp no
    rw [inherited_constructor.2] at hit
    cases hit⟩

end JsProof.Test262.RegExpSplitDynamic.SplitFlow
