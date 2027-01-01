import JPreservationSegment

/-!
Public preservation theorems on the projected rules. Matching a command
never inspects its output. The same command can therefore be reused
across different result witnesses and different derivation relations.
-/
namespace JsProof.JSCert.Typed.Invariant.Window
open Concrete Total
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

/-- File launch is distinct from the four in-context judgment families. -/
inductive Command where
  | launch (program : T)
  | run (s c : T) (a : Ty) (code : T)

def command : Judgment → Command
  | .javascript p _ => .launch p.val
  | .prog s c p _ => .run s.val c.val .t_ext_prog p.val
  | .stat s c p _ => .run s.val c.val .t_ext_stat p.val
  | .expr s c p _ => .run s.val c.val .t_ext_expr p.val
  | @Judgment.spec a s c p _ => .run s.val c.val (.request a) p.val

def produced : Judgment → T
  | .javascript _ o | .prog _ _ _ o | .stat _ _ _ o | .expr _ _ _ o => o.val
  | .spec _ _ _ o => o.val

variable {s c e v t r o : T} {a : Ty} {j j' : Judgment}

theorem prediction (h : Trace j) (atStart : command j = .run s c a e) :
    Agrees s c e (produced j) := by
  cases j <;> cases atStart <;> exact h.agrees

theorem valid_entry (atStart : command j = .run s c a e)
    (hs : StateOK s) (hc : Context s c) (code : Code s a e) : InputOK j := by
  cases j <;> cases atStart <;> exact entered hs hc code

structure Certified (j : Judgment) (s c t r : T) : Prop where
  input : InputOK j
  output : OutputOK j
  exact : produced j = done t r
  final : StateOK t
  context : Context t c
  frame : Later s t
  result : Result t r

theorem Segment.certify (segment : Segment s c a e t r)
    (hs : StateOK s) (hc : Context s c) (atStart : command j = .run s c a e)
    (h : Trace j) : Certified j s c t r := by
  have got := segment.exact hs hc (prediction h atStart)
  obtain ⟨ht,l,hr⟩ := segment.post hs hc
  have out : Outcome (produced j) := got.symm ▸ Outcome.terminated ht hr
  refine ⟨valid_entry atStart hs hc (segment.code hs),?_,got,ht,hc.later l,l,hr⟩
  cases j <;> cases atStart
  · exact ⟨out.clean,out⟩
  · exact ⟨out.clean,out⟩
  · exact ⟨out.clean,out⟩
  · cases segment

theorem Segment.unique (segment : Segment s c a e t r)
    (hs : StateOK s) (hc : Context s c) (atStart : command j = .run s c a e)
    (same : command j' = command j) (h : Trace j) (h' : Trace j') :
    produced j = produced j' :=
  (segment.certify hs hc atStart h).exact.trans
    (segment.certify hs hc (same.trans atStart) h').exact.symm

/-- These three requests are specified independently of any result hypothesis. -/
inductive Fetch (s c : T) : T → T → Prop where
  | get {v : T} : Value s v → Fetch s c (.node "spec_get_value" [v]) v
  | read {e v : T} : Atom c e v → Fetch s c (.node "spec_expr_get_value" [e]) v
  | completed {v : T} : Value s v →
      Fetch s c (.node "spec_expr_get_value_1" [normalOut s v]) v

theorem Fetch.value (f : Fetch s c e v) (hc : Context s c) : Value s v := by
  cases f with
  | read h => exact h.value hc
  | get h | completed h => exact h

theorem Fetch.code (f : Fetch s c e v) (hs : StateOK s) :
    Code s (.request .t_value) e := by
  cases f with
  | get h => exact .node (.group24 .spec_get_value_1) r762 (.args (.normal (.value h)) .noArgs)
  | read h =>
    exact .node (.group23 .spec_expr_get_value_1) r724 (.args (.source h.source) .noArgs)
  | completed h =>
    exact .node (.group23 .spec_expr_get_value_1_1) r725
      (.args (out_code hs (.refl s) (.value h)) .noArgs)

theorem Fetch.normalized (f : Fetch s c e v) (hs : StateOK s) (hc : Context s c)
    (atStart : command j = .run s c (.request .t_value) e) (h : Trace j) :
    InputOK j ∧ (produced j).ok = true ∧ Gives s v (produced j) := by
  have pred : Agrees s c e (produced j) := prediction h atStart
  have got : Gives s v (produced j) := by
    cases f with
    | get val =>
      have raw : Value s (asVal v) := by rw [Value_asVal val]; exact val
      have res := pred hs hc (.get raw) rfl
      rwa [Value_asVal val] at res
    | read atom => exact pred hs hc (.read atom) rfl
    | completed val => exact pred hs hc (.readResult val) rfl
  refine ⟨valid_entry atStart hs hc (f.code hs),?_,got⟩
  obtain ⟨raw,out,eq⟩ := got
  rw [out]
  exact answer_ok hs (eq.symm ▸ f.value hc)

/-- Sufficient for inverting asVal. Includes every non-Number value. -/
def UniqueRaw (v : T) : Prop := ∀ i : Int, v ≠ num (.ofInt i)

theorem Gives.exact (h : Gives s v o) (safe : UniqueRaw v) : o = answer s v := by
  obtain ⟨x,rfl,eq⟩ := h
  have same : x = v := by
    cases x with
    | z i => exact False.elim (safe i eq.symm)
    | _ => exact eq
  rw [same]

theorem Fetch.exact (f : Fetch s c e v) (hs : StateOK s) (hc : Context s c)
    (atStart : command j = .run s c (.request .t_value) e) (h : Trace j)
    (safe : UniqueRaw v) : InputOK j ∧ OutputOK j ∧ produced j = answer s v := by
  obtain ⟨input,ok,got⟩ := f.normalized hs hc atStart h
  have res := got.exact safe
  have reply : Reply .t_value (produced j) :=
    res.symm ▸ Reply.returned hs (.value (f.value hc))
  refine ⟨input,?_,res⟩
  cases j <;> cases atStart
  exact ⟨ok,reply⟩


end JsProof.JSCert.Typed.Invariant.Window
