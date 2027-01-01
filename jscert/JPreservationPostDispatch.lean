import JPreservationPostLoop

/-! Invert the three result inspections. A matching continue reaches
    the test directly. A matching break exits before the test. -/
namespace JsProof.JSCert.Typed.Invariant.PostLoop
open Concrete Total Window Control
open Loop (Ready update mode Mode ordinary stop skip targeted skip_iff stop_iff normal_iff Returned Labels Slot)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {n : Nat} {s c l e p v t r out : T}

def finish (l s v r out : T) (next : Prop) : Prop :=
  match mode l r with
  | .again => next
  | .exit => out = normalOut s v
  | .propagate => out = done s r

theorem finish_expand (next : Prop) : finish l s v r out next ↔
    if skip l r then next else if stop l r then out = normalOut s v else
      if ordinary r then next else out = done s r := by
  unfold finish Loop.mode
  cases skip l r <;> cases stop l r <;> cases ordinary r <;> rfl

theorem finish.map {a b : Prop} (h : finish l s v r out a) (f : a → b) :
    finish l s v r out b := by
  unfold finish at *
  cases eq : mode l r <;> rw [eq] at h <;> first | assumption | exact f h

private theorem normal_at (ready : Ready s c l e p v) (hr : Result s r) :
    Within cfg n s c (checkNormal l e p v r) out →
    if ordinary r then Within cfg n s c (testAt l e p v) out else out = done s r := by
  rintro ⟨st,cx,x,o,entry,env,code,rfl,d⟩
  unfold checkNormal at code
  rcases d.grow.inspect code (by decide) with b | rule
  · exact False.elim (b.invalid (by rw [code]; rfl))
  change Layer (Control.Bounded cfg n) .stat_do_while_5 st cx x o at rule
  cases rule with
  | red_stat_do_while_5_abort _ _ labs body expr rv res bad =>
    change op {} "stat_do_while_5" [labs.val,body.val,expr.val,rv.val,res.val] = _ at code
    have eq := (Catch.quint (unwrap r915 code).2).2.2.2.2
    have neg := mt (normal_iff (x := res) ready.state (eq.symm ▸ hr)).mpr bad
    rw [eq] at neg
    rw [ite_eq_right neg]
    change op {} "out_ter" [st.val,res.val] = _
    rw [entry,eq,emit ready.state hr]
  | red_stat_do_while_5_normal _ _ labs body expr rv res _ good child =>
    change op {} "stat_do_while_5" [labs.val,body.val,expr.val,rv.val,res.val] = _ at code
    obtain ⟨a,b,d,f,eq⟩ := Catch.quint (unwrap r915 code).2
    have normal := (normal_iff (x := res) ready.state (eq.symm ▸ hr)).mp good
    rw [eq] at normal
    rw [ite_eq_left normal]
    refine Within.adjust child entry env ?_ rfl
    change op {} "stat_do_while_6" [labs.val,body.val,expr.val,rv.val] = _
    rw [a,b,d,f]
    exact at_test ready

private theorem break_at (ready : Ready s c l e p v) (hr : Result s r) :
    Within cfg n s c (checkBreak l e p v r) out →
    if stop l r then out = normalOut s v else
      if ordinary r then Within cfg n s c (testAt l e p v) out else out = done s r := by
  rintro ⟨st,cx,x,o,entry,env,code,rfl,d⟩
  unfold checkBreak at code
  rcases d.grow.inspect code (by decide) with b | rule
  · exact False.elim (b.invalid (by rw [code]; rfl))
  change Layer (Control.Bounded cfg n) .stat_do_while_4 st cx x o at rule
  cases rule with
  | red_stat_do_while_4_break _ _ labs body expr rv res hit =>
    change op {} "stat_do_while_4" [labs.val,body.val,expr.val,rv.val,res.val] = _ at code
    obtain ⟨a,_,_,f,eq⟩ := Catch.quint (unwrap r914 code).2
    have ok := (stop_iff (x := res) (labs := labs) ready.state
      (eq.symm ▸ hr) (a.symm ▸ ready.labels.clean)).mp hit
    rw [a,eq] at ok
    rw [ite_eq_left ok]
    change op {} "out_ter" [st.val,op {} "res_normal" [rv.val]] = _
    rw [entry,f,emit_normal ready.state ready.saved]
  | red_stat_do_while_4_not_break _ _ labs body expr rv res _ miss child =>
    change op {} "stat_do_while_4" [labs.val,body.val,expr.val,rv.val,res.val] = _ at code
    obtain ⟨a,b,d,f,eq⟩ := Catch.quint (unwrap r914 code).2
    have neg := mt (stop_iff (x := res) (labs := labs) ready.state
      (eq.symm ▸ hr) (a.symm ▸ ready.labels.clean)).mpr miss
    rw [a,eq] at neg
    rw [ite_eq_right neg]
    apply normal_at ready hr
    refine Within.adjust child entry env ?_ rfl
    change op {} "stat_do_while_5" [labs.val,body.val,expr.val,rv.val,res.val] = _
    rw [a,b,d,f,eq]
    exact node_eq r915 (clean ready (hr.clean ready.state))

theorem dispatched (ready : Ready s c l e p v) (hr : Result s r) :
    Within cfg n s c (checkContinue l e p v r) out →
    finish l s v r out (Within cfg n s c (testAt l e p v) out) := by
  rw [finish_expand]
  rintro ⟨st,cx,x,o,entry,env,code,rfl,d⟩
  unfold checkContinue at code
  rcases d.grow.inspect code (by decide) with b | rule
  · exact False.elim (b.invalid (by rw [code]; rfl))
  change Layer (Control.Bounded cfg n) .stat_do_while_3 st cx x o at rule
  cases rule with
  | red_stat_do_while_3_continue _ _ labs body expr rv res _ hit child =>
    change op {} "stat_do_while_3" [labs.val,body.val,expr.val,rv.val,res.val] = _ at code
    obtain ⟨a,b,d,f,eq⟩ := Catch.quint (unwrap r913 code).2
    have ok := (skip_iff (x := res) (labs := labs) ready.state
      (eq.symm ▸ hr) (a.symm ▸ ready.labels.clean)).mp hit
    rw [a,eq] at ok
    rw [ite_eq_left ok]
    refine Within.adjust child entry env ?_ rfl
    change op {} "stat_do_while_6" [labs.val,body.val,expr.val,rv.val] = _
    rw [a,b,d,f]
    exact at_test ready
  | red_stat_do_while_3_not_continue _ _ labs body expr rv res _ miss child =>
    change op {} "stat_do_while_3" [labs.val,body.val,expr.val,rv.val,res.val] = _ at code
    obtain ⟨a,b,d,f,eq⟩ := Catch.quint (unwrap r913 code).2
    have neg := mt (skip_iff (x := res) (labs := labs) ready.state
      (eq.symm ▸ hr) (a.symm ▸ ready.labels.clean)).mpr miss
    rw [a,eq] at neg
    rw [ite_eq_right neg]
    apply break_at ready hr
    refine Within.adjust child entry env ?_ rfl
    change op {} "stat_do_while_4" [labs.val,body.val,expr.val,rv.val,res.val] = _
    rw [a,b,d,f,eq]
    exact node_eq r914 (clean ready (hr.clean ready.state))

end JsProof.JSCert.Typed.Invariant.PostLoop
