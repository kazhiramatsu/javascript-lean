import JPreservationDispatch
import JPreservationCertified

/-!
All finite derivations of either actual relation have the same concrete
completion on a common segment. This neither assumes total execution of
the entire ES5 language nor postulates determinism of unrelated rules.
-/
namespace JsProof.JSCert.Typed.Invariant.Window
open Concrete Total
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

variable {cfg cfg' : Input} {s c e v t r : T} {a : Ty} {j j' : Judgment}

theorem Segment.reference (p : Segment s c a e t r)
    (hs : StateOK s) (hc : Context s c) (start : command j = .run s c a e)
    (h : Derives cfg j) : Certified j s c t r :=
  p.certify hs hc start (reference_trace h)

theorem Segment.execution (p : Segment s c a e t r)
    (hs : StateOK s) (hc : Context s c) (start : command j = .run s c a e)
    (h : Execution.Derives cfg j) : Certified j s c t r :=
  p.certify hs hc start (execution_trace h)

theorem Segment.coincide (p : Segment s c a e t r)
    (hs : StateOK s) (hc : Context s c) (start : command j = .run s c a e)
    (same : command j' = command j)
    (h : Derives cfg j) (h' : Execution.Derives cfg' j') : produced j = produced j' :=
  p.unique hs hc start same (reference_trace h) (execution_trace h')

theorem Segment.deterministic (p : Segment s c a e t r)
    (hs : StateOK s) (hc : Context s c) (start : command j = .run s c a e)
    (same : command j' = command j)
    (h : Execution.Derives cfg j) (h' : Execution.Derives cfg' j') :
    produced j = produced j' :=
  p.unique hs hc start same (execution_trace h) (execution_trace h')

theorem Fetch.coincide (f : Fetch s c e v) (hs : StateOK s) (hc : Context s c)
    (start : command j = .run s c (.request .t_value) e) (same : command j' = command j)
    (h : Derives cfg j) (h' : Execution.Derives cfg' j') :
    Gives s v (produced j) ∧ Gives s v (produced j') :=
  ⟨(f.normalized hs hc start (reference_trace h)).2.2,
    (f.normalized hs hc (same.trans start) (execution_trace h')).2.2⟩

theorem Fetch.execution (f : Fetch s c e v) (hs : StateOK s) (hc : Context s c)
    (start : command j = .run s c (.request .t_value) e)
    (h : Execution.Derives cfg j) (safe : UniqueRaw v) :
    InputOK j ∧ OutputOK j ∧ produced j = answer s v :=
  f.exact hs hc start (execution_trace h) safe


end JsProof.JSCert.Typed.Invariant.Window
