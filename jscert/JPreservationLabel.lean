import JPreservationSequenceCompose

/-!
ES5 labelled statements from JsPrettyRules.v 659–671. A matching
break becomes a normal completion carrying the original payload.
Other abrupt completions are forwarded, including labelled continue.
-/
namespace JsProof.JSCert.Typed.Invariant.Labeled
open Concrete Total Window Control Sequence
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

def wrap (key stmt : T) := T.node "stat_label" [key,stmt]
def named (key : T) := T.node "label_string" [key]
def hit (label r : T) := (r.atN 0).tag == "restype_break" && label == r.atN 2
def consume (label r : T) := if hit label r then result "normal" (r.atN 1) else r

variable {s t v r k l p : T}

theorem named_label (name : Name k) : Label (named k) := .inr ⟨k,rfl,name⟩

theorem named_code (name : Name k) : op {} "label_string" [k] = named k :=
  node_eq r303 (single_ok name.clean)

theorem wrap_source (name : Name k) (stmt : Source .t_stat p) : Source .t_stat (wrap k p) :=
  .node rfl (.group29 .stat_label_2) r934 (.args (.text name) (.args stmt .noArgs))

theorem wrap_code (name : Name k) (stmt : Source .t_stat p) : op {} "stat_label" [k,p] = wrap k p :=
  node_eq r934 (both_ok name.clean stmt.clean)

theorem intercept (label t r : T) :
    caught (.node "stat_label_1" [label,done t r]) = hit label r := by rfl

theorem if_miss (h : hit l r = false) : consume l r = r := by simp [consume,h]

theorem matched (label value : T) :
    consume label (result "break" value label) = result "normal" value := by
  have eq : hit label (result "break" value label) = true :=
    (T.beq_iff _ _).mpr rfl
  unfold consume
  rw [eq,ite_eq_left rfl]
  change result "normal" (asVal value) = result "normal" value
  simp only [result,idempotent]

theorem missed {other : T} (different : l ≠ other) (value : T) :
    consume l (result "break" value other) = result "break" value other := by
  apply if_miss
  change (l == other) = false
  cases eq : l == other with
  | false => rfl
  | true => exact False.elim (different ((T.beq_iff _ _).mp eq))

theorem selected (complete : Result s r) (matchLabel : hit l r = true) :
    ∃ v, Saved s v ∧ r = result "break" v l := by
  cases complete with
  | @stopped x lab saved _ =>
    have eq : l = lab := (T.beq_iff _ _).mp matchLabel
    exact ⟨x,saved,by rw [eq]⟩
  | _ =>
    change false = true at matchLabel
    cases matchLabel

theorem preserved (complete : Result s r) : Result s (consume l r) := by
  cases h : hit l r with
  | false => rw [if_miss h]; exact complete
  | true =>
    obtain ⟨v,saved,rfl⟩ := selected complete h
    rw [matched]
    exact .normal saved.normal

theorem normal_type : F.restype_normal_0.val = atom "restype_normal" :=
  node_eq (k := "restype_normal") (xs := []) r480 rfl

theorem break_type : F.restype_break_0.val = atom "restype_break" :=
  node_eq (k := "restype_break") (xs := []) r478 rfl

theorem break_result (slot : v.ok = true) (label : l.ok = true) :
    op {} "res_intro" [F.restype_break_0.val,v,l] = result "break" v l := by
  rw [break_type]
  exact compute_eq r470 (three_ok (by simp [atom,T.ok]) slot label) rfl

theorem decode_break (eq : op {} "res_intro" [F.restype_break_0.val,v,l] = r)
    (ok : r.ok = true) : r = result "break" v l ∧ v.ok = true := by
  have clean := inputs (show (op {} "res_intro" [F.restype_break_0.val,v,l]).ok = true by
    rw [eq]; exact ok)
  have tail := Shape.both (Bool.and_eq_true_iff.mp clean).2
  exact ⟨eq.symm.trans (break_result tail.1 tail.2),tail.1⟩

end JsProof.JSCert.Typed.Invariant.Labeled
