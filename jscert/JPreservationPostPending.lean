import JPreservationPostDispatch

/-! Construct the derivation selected by the three tests. The generic
    propagation rule is an additional possibility at do_while_2 only
    when it yields exactly the same abrupt result. -/
namespace JsProof.JSCert.Typed.Invariant.PostLoop
open Concrete Total Window Control
open Loop (Ready update mode Mode ordinary stop skip targeted skip_iff stop_iff normal_iff Returned Labels Slot)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {n : Nat} {s c l e p v t r out : T}

theorem dispatch_iff (h : Ready s c l e p v) (hr : Result s r) :
    Runs cfg s c (checkContinue l e p v r) out ↔
    finish l s v r out (Runs cfg s c (testAt l e p v) out) := by
  constructor
  · intro run
    obtain ⟨n,tree⟩ := within_iff.mp run
    exact (dispatched h hr tree).map Within.erase
  · rw [finish_expand]
    have ok := clean h (hr.clean h.state)
    have input : (F.stat_do_while_3_5 h.labs h.stmt h.x h.rv (h.res hr)).val =
        checkContinue l e p v r := node_eq (k := "stat_do_while_3") r913 ok
    have ctest := skip_iff (x := h.res hr) (labs := h.labs) h.state hr h.labels.clean
    have btest := stop_iff (x := h.res hr) (labs := h.labs) h.state hr h.labels.clean
    have ntest := normal_iff (x := h.res hr) h.state hr
    split
    · next hit =>
      intro test
      obtain ⟨o,eq,d⟩ := h.take (at_test h) test
      exact Runs.adjust (.red_stat_do_while_3_continue h.st h.cx h.labs h.stmt h.x h.rv
        (h.res hr) o (ctest.mpr hit) d) rfl rfl input eq
    · next miss =>
      have leave := Execution.Derives.red_stat_do_while_3_not_continue
        (cfg := cfg) h.st h.cx h.labs h.stmt h.x h.rv (h.res hr)
      split
      · next hit =>
        intro eq
        have exit := Execution.Derives.red_stat_do_while_4_break (cfg := cfg) h.st h.cx
          h.labs h.stmt h.x h.rv (h.res hr) (btest.mpr hit)
        exact Runs.adjust (leave _ (mt ctest.mp miss) exit) rfl rfl input
          ((emit_normal h.state h.saved).trans eq.symm)
      · next unhandled =>
        have pass := Execution.Derives.red_stat_do_while_4_not_break
          (cfg := cfg) h.st h.cx h.labs h.stmt h.x h.rv (h.res hr)
        split
        · next good =>
          intro test
          obtain ⟨o,eq,d⟩ := h.take (at_test h) test
          have normal := Execution.Derives.red_stat_do_while_5_normal h.st h.cx
            h.labs h.stmt h.x h.rv (h.res hr) o (ntest.mpr good) d
          exact Runs.adjust (leave _ (mt ctest.mp miss) (pass _ (mt btest.mp unhandled) normal))
            rfl rfl input eq
        · next bad =>
          intro eq
          have escape := Execution.Derives.red_stat_do_while_5_abort (cfg := cfg) h.st h.cx
            h.labs h.stmt h.x h.rv (h.res hr) (mt ntest.mp bad)
          exact Runs.adjust (leave _ (mt ctest.mp miss) (pass _ (mt btest.mp unhandled) escape))
            rfl rfl input ((emit h.state hr).trans eq.symm)

theorem bypass_mode {x : Ext} {o : Out} (state : StateOK t) (hr : Result t r)
    (b : Bypass x o) (code : x.val = pending l e p v t r) : mode l r = .propagate := by
  rcases terminal_cases hr with ⟨u,n,rfl⟩ | ⟨abrupt,_⟩
  · exact False.elim (Sequence.cannot_skip b (by rw [code]; rfl) state n)
  have free : ¬ (stop l r || skip l r) = true := by
    intro intercepted
    exact Sequence.intercepted b (by rw [code,pending_caught,intercepted])
  have noSkip : ¬ skip l r = true := fun taken => free (by rw [taken,Bool.or_true])
  have noStop : ¬ stop l r = true := fun taken => free (by rw [taken]; rfl)
  have noNormal : ¬ ordinary r = true := fun normal => abrupt (beq_iff_eq.mp normal)
  unfold Loop.mode
  rw [ite_eq_right noSkip,ite_eq_right noStop,ite_eq_right noNormal]

theorem pending_at (ready : Ready t c l e p v) (hr : Result t r) :
    Within cfg n s c (pending l e p v t r) out →
    finish l t (update v r) r out (Within cfg n t c (testAt l e p (update v r)) out) := by
  have saved := ready.update hr
  rintro ⟨st,cx,x,o,_,env,code,rfl,d⟩
  unfold pending at code
  rcases d.grow.inspect code (by decide) with b | rule
  · have modeEq := bypass_mode (l := l) (e := e) (p := p) (v := v) ready.state hr b code
    unfold finish
    rw [modeEq]
    exact b.selected (by rw [code]; rfl)
  change Layer (Control.Bounded cfg n) .stat_do_while_2 st cx x o at rule
  cases rule with
  | red_stat_do_while_2 updated _ after _ labs body expr rv res _ selected child =>
    change op {} "stat_do_while_2" [labs.val,body.val,expr.val,rv.val,
      op {} "out_ter" [after.val,res.val]] = _ at code
    obtain ⟨a,b,d,f,g⟩ := Catch.quint (unwrap r912 code).2
    obtain ⟨same,eq⟩ := Sequence.read_result (v := res) g
    have actual := choose_eq (x := res) (by rw [eq]; exact hr.clean ready.state) selected
    rw [f,eq] at actual
    apply dispatched saved hr
    refine Within.adjust child same env ?_ rfl
    change op {} "stat_do_while_3" [labs.val,body.val,expr.val,updated.val,res.val] = _
    rw [a,b,d,actual,eq]
    exact node_eq r913 (clean saved (hr.clean ready.state))

theorem pending_iff (start : Has .t_state s) (ready : Ready t c l e p v) (hr : Result t r) :
    Runs cfg s c (pending l e p v t r) out ↔
    finish l t (update v r) r out (Runs cfg t c (testAt l e p (update v r)) out) := by
  have saved := ready.update hr
  constructor
  · intro run
    obtain ⟨n,tree⟩ := within_iff.mp run
    exact (pending_at ready hr tree).map Within.erase
  · intro step
    have ok := hr.clean ready.state
    have input : (F.stat_do_while_3_5 ready.labs ready.stmt ready.x saved.rv (ready.res hr)).val =
        checkContinue l e p (update v r) r := node_eq (k := "stat_do_while_3") r913 (clean saved ok)
    obtain ⟨o,eq,d⟩ := saved.take input ((dispatch_iff saved hr).mpr step)
    have guard : saved.rv = choose (F.res_value_1 (ready.res hr) = F.resvalue_empty_0)
        ready.rv (F.res_value_1 (ready.res hr)) :=
      Subtype.ext (choose_eq (x := ready.res hr) (b := ready.rv) ok rfl).symm
    have run := Execution.Derives.red_stat_do_while_2 saved.rv ⟨s,start⟩ ready.st ready.cx
      ready.labs ready.stmt ready.x ready.rv (ready.res hr) o guard d
    refine Runs.adjust run rfl rfl ?_ eq
    change op {} "stat_do_while_2" [l,p,e,v,op {} "out_ter" [t,r]] = _
    rw [emit ready.state hr]
    exact node_eq r912 (clean ready (Outcome.clean (.terminated ready.state hr)))

end JsProof.JSCert.Typed.Invariant.PostLoop
