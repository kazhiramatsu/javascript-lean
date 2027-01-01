import JPreservationLoopPost

/-!
The generic abort rule competes at stat_while_3. A matching break or
continue is intercepted there, and a normal result cannot be abrupt.
For all other completions the competitor produces the same result as
the explicit sequence of completion tests.
-/
namespace JsProof.JSCert.Typed.Invariant.Loop
open Concrete Total Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {n : Nat} {s c l e p v t r out : T}

theorem bypass_mode {x : Ext} {o : Out} (state : StateOK t) (hr : Result t r)
    (b : Bypass x o) (code : x.val = pending l e p v t r) : mode l r = .propagate := by
  rcases terminal_cases hr with ⟨u,n,rfl⟩ | ⟨abrupt,_⟩
  · exact False.elim (Sequence.cannot_skip b (by rw [code]; rfl) state n)
  have free : ¬ (stop l r || skip l r) = true := by
    intro guarded
    exact Sequence.intercepted b (by rw [code,pending_caught,guarded])
  have noSkip : ¬ skip l r = true := fun taken => free (by rw [taken,Bool.or_true])
  have noStop : ¬ stop l r = true := fun taken => free (by rw [taken]; rfl)
  have noNormal : ¬ ordinary r = true := fun normal => abrupt (beq_iff_eq.mp normal)
  unfold mode
  rw [ite_eq_right noSkip,ite_eq_right noStop,ite_eq_right noNormal]

theorem pending_at (ready : Ready t c l e p v) (hr : Result t r) :
    Within cfg n s c (pending l e p v t r) out → followsAt cfg n t c l e p (update v r) r out := by
  have saved := ready.update hr
  rintro ⟨st,cx,x,o,_,env,code,rfl,d⟩
  unfold pending at code
  rcases d.grow.inspect code (by decide) with b | rule
  · have modeEq := bypass_mode (l := l) (e := e) (p := p) (v := v) ready.state hr b code
    unfold followsAt
    rw [modeEq]
    exact b.selected (by rw [code]; rfl)
  change Layer (Control.Bounded cfg n) .stat_while_3 st cx x o at rule
  cases rule with
  | red_stat_while_3 rv _ after _ labs expr body updated res _ selected child =>
    change op {} "stat_while_3" [labs.val,expr.val,body.val,rv.val,
      op {} "out_ter" [after.val,res.val]] = _ at code
    obtain ⟨a,b,d,f,g⟩ := Catch.quint (unwrap r977 code).2
    obtain ⟨same,eq⟩ := Sequence.read_result (v := res) g
    have actual := choose_eq (x := res) (by rw [eq]; exact hr.clean ready.state) selected
    rw [f,eq] at actual
    apply continue_at saved hr
    refine Within.adjust child same env ?_ rfl
    change op {} "stat_while_4" [labs.val,expr.val,body.val,updated.val,res.val] = _
    rw [a,b,d,actual,eq]
    exact node_eq r978 (saved.clean (hr.clean ready.state))

theorem pending_iff (start : Has .t_state s) (ready : Ready t c l e p v) (hr : Result t r) :
    Runs cfg s c (pending l e p v t r) out ↔ follows cfg t c l e p (update v r) r out := by
  have saved := ready.update hr
  constructor
  · intro run
    obtain ⟨n,tree⟩ := within_iff.mp run
    exact (pending_at ready hr tree).erase
  · intro step
    have ok := hr.clean ready.state
    have input : (F.stat_while_4_5 ready.labs ready.x ready.stmt saved.rv (ready.res hr)).val =
        checkContinue l e p (update v r) r := node_eq (k := "stat_while_4") r978 (saved.clean ok)
    obtain ⟨o,eq,d⟩ := saved.take input ((continue_test saved hr).mpr step)
    have guard : saved.rv = choose (F.res_value_1 (ready.res hr) ≠ F.resvalue_empty_0)
        (F.res_value_1 (ready.res hr)) ready.rv :=
      Subtype.ext (choose_eq (x := ready.res hr) (b := ready.rv) ok rfl).symm
    have run := Execution.Derives.red_stat_while_3 ready.rv ⟨s,start⟩ ready.st ready.cx ready.labs
      ready.x ready.stmt saved.rv (ready.res hr) o guard d
    refine Runs.adjust run rfl rfl ?_ eq
    change op {} "stat_while_3" [l,e,p,v,op {} "out_ter" [t,r]] = _
    rw [emit ready.state hr]
    exact node_eq r977 (ready.clean (Outcome.clean (.terminated ready.state hr)))

end JsProof.JSCert.Typed.Invariant.Loop
