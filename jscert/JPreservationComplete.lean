import JPreservationExt
import JPreservationExistence

/-!
Elimination and introduction give a decision theorem for each segment.
The relation parameter is sandwiched between the constructed witnesses
and the independently checked overapproximation of the step relation.
-/
namespace JsProof.JSCert.Typed.Invariant.Window
open Concrete Total
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

structure Projects (D : Judgment → Prop) : Prop where
  trace : ∀ {j}, D j → Trace j
  accept : ∀ {j}, Paired j → D j

variable {s : E .t_state} {c : E .t_execution_ctx} {e t r v : T}
         {a : Ty} {j : Judgment} {D : Judgment → Prop}

theorem Segment.characterize (p : Segment s.val c.val a e t r)
    (hs : StateOK s.val) (hc : Context s.val c.val) (typed : Has .t_state t)
    (start : command j = .run s.val c.val a e) (bridge : Projects D) :
    D j ↔ produced j = done t r := by
  constructor
  · exact fun h => (p.certify hs hc start (bridge.trace h)).exact
  · intro out
    obtain ⟨g,cmd,both⟩ := p.admits hs hc typed
    have d := bridge.accept both
    have result := (p.certify hs hc cmd (bridge.trace d)).exact
    have eq := judgment_ext (cmd.trans start.symm) (result.trans out.symm)
    exact eq ▸ d

theorem Segment.total (p : Segment s.val c.val a e t r)
    (hs : StateOK s.val) (hc : Context s.val c.val) (typed : Has .t_state t)
    (bridge : Projects D) :
    ∃ j, command j = .run s.val c.val a e ∧ D j ∧ Certified j s.val c.val t r ∧
      ∀ j', command j' = command j → D j' → j' = j := by
  obtain ⟨j,start,both⟩ := p.admits hs hc typed
  have d := bridge.accept both
  have expected := p.certify hs hc start (bridge.trace d)
  refine ⟨j,start,d,expected,?_⟩
  intro j' same h
  have observed := p.certify hs hc (same.trans start) (bridge.trace h)
  exact judgment_ext same (observed.exact.trans expected.exact.symm)

theorem Fetch.characterize (f : Fetch s.val c.val e v)
    (hs : StateOK s.val) (hc : Context s.val c.val) (safe : UniqueRaw v)
    (start : command j = .run s.val c.val (.request .t_value) e) (bridge : Projects D) :
    D j ↔ produced j = answer s.val v := by
  constructor
  · exact fun h => (f.exact hs hc start (bridge.trace h) safe).2.2
  · intro out
    obtain ⟨_,cmd,result,both⟩ := f.exists_exact hs hc
    have eq := judgment_ext (cmd.trans start.symm) (result.trans out.symm)
    exact eq ▸ bridge.accept both


end JsProof.JSCert.Typed.Invariant.Window
