import JPreservationLoopGuards
import JPreservationHeight

/-!
After the value has been saved, a normal or matching continue re-enters
the loop. A matching break exits with the saved value. All other abrupt
completions keep the original payload.
-/
namespace JsProof.JSCert.Typed.Invariant.Loop
open Concrete Total Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {n : Nat} {s c l e p v t r out : T}

theorem Ready.take (ready : Ready s c l e p v) {x : Ext} {code}
    (same : x.val = code) (run : Runs cfg s c code out) :
    ∃ o : Out, o.val = out ∧ Execution.Derives cfg (.stat ready.st ready.cx x o) := by
  rw [← same] at run
  exact Runs.project (s := ready.st) (c := ready.cx) (e := x) run

def afterBreak (cfg : Input) (s c l e p v r out : T) :=
  if ordinary r then Runs cfg s c (head l e p v) out else out = done s r

def afterContinue (cfg : Input) (s c l e p v r out : T) :=
  if stop l r then out = normalOut s v else afterBreak cfg s c l e p v r out

/-- The forward directions expose the height of any re-entry. -/
def afterBreakAt (cfg : Input) (n : Nat) (s c l e p v r out : T) :=
  if ordinary r then Within cfg n s c (head l e p v) out else out = done s r

def afterContinueAt (cfg : Input) (n : Nat) (s c l e p v r out : T) :=
  if stop l r then out = normalOut s v else afterBreakAt cfg n s c l e p v r out

def followsAt (cfg : Input) (n : Nat) (s c l e p v r out : T) :=
  match mode l r with
  | .again => Within cfg n s c (head l e p v) out
  | .exit => out = normalOut s v
  | .propagate => out = done s r

theorem afterBreakAt.erase (h : afterBreakAt cfg n s c l e p v r out) :
    afterBreak cfg s c l e p v r out := by
  unfold afterBreakAt at h
  unfold afterBreak
  split <;> split at h <;> first | assumption | exact h.erase | contradiction

theorem afterContinueAt.erase (h : afterContinueAt cfg n s c l e p v r out) :
    afterContinue cfg s c l e p v r out := by
  unfold afterContinueAt at h
  unfold afterContinue
  split <;> split at h <;> first | assumption | exact h.erase | contradiction

theorem normal_at (ready : Ready s c l e p v) (hr : Result s r) :
    Within cfg n s c (checkNormal l e p v r) out → afterBreakAt cfg n s c l e p v r out := by
  unfold afterBreakAt
  rintro ⟨st,cx,x,o,entry,env,code,rfl,d⟩
  unfold checkNormal at code
  rcases d.grow.inspect code (by decide) with b | rule
  · exact False.elim (b.invalid (by rw [code]; rfl))
  change Layer (Control.Bounded cfg n) .stat_while_6 st cx x o at rule
  cases rule with
  | red_stat_while_6_abort _ _ labs expr body rv res bad =>
    change op {} "stat_while_6" [labs.val,expr.val,body.val,rv.val,res.val] = _ at code
    have eq := (Catch.quint (unwrap r980 code).2).2.2.2.2
    have neg := mt (normal_iff (x := res) ready.state (eq.symm ▸ hr)).mpr bad
    rw [eq] at neg
    rw [ite_eq_right neg]
    change op {} "out_ter" [st.val,res.val] = _
    rw [entry,eq,emit ready.state hr]
  | red_stat_while_6_normal _ _ labs expr body rv res _ good child =>
    change op {} "stat_while_6" [labs.val,expr.val,body.val,rv.val,res.val] = _ at code
    obtain ⟨a,b,d,f,eq⟩ := Catch.quint (unwrap r980 code).2
    have normal := (normal_iff (x := res) ready.state (eq.symm ▸ hr)).mp good
    rw [eq] at normal
    rw [ite_eq_left normal]
    refine Within.adjust child entry env ?_ rfl
    change op {} "stat_while_1" [labs.val,expr.val,body.val,rv.val] = _
    rw [a,b,d,f]
    exact ready.head

theorem normal_test (ready : Ready s c l e p v) (hr : Result s r) :
    Runs cfg s c (checkNormal l e p v r) out ↔ afterBreak cfg s c l e p v r out := by
  unfold afterBreak
  constructor
  · intro run
    obtain ⟨n,tree⟩ := within_iff.mp run
    exact (normal_at ready hr tree).erase
  · have code : (F.stat_while_6_5 ready.labs ready.x ready.stmt ready.rv (ready.res hr)).val =
        checkNormal l e p v r := node_eq (k := "stat_while_6") r980 (ready.clean (hr.clean ready.state))
    have guard := normal_iff (x := ready.res hr) ready.state hr
    split
    · next good =>
      intro run
      obtain ⟨o,eq,d⟩ := ready.take ready.head run
      exact Runs.adjust (.red_stat_while_6_normal ready.st ready.cx ready.labs ready.x ready.stmt
        ready.rv (ready.res hr) o (guard.mpr good) d) rfl rfl code eq
    · next bad =>
      intro eq
      exact Runs.adjust (.red_stat_while_6_abort ready.st ready.cx ready.labs ready.x ready.stmt
        ready.rv (ready.res hr) (mt guard.mp bad)) rfl rfl code ((emit ready.state hr).trans eq.symm)

theorem break_at (ready : Ready s c l e p v) (hr : Result s r) :
    Within cfg n s c (checkBreak l e p v r) out → afterContinueAt cfg n s c l e p v r out := by
  unfold afterContinueAt
  rintro ⟨st,cx,x,o,entry,env,code,rfl,d⟩
  unfold checkBreak at code
  rcases d.grow.inspect code (by decide) with b | rule
  · exact False.elim (b.invalid (by rw [code]; rfl))
  change Layer (Control.Bounded cfg n) .stat_while_5 st cx x o at rule
  cases rule with
  | red_stat_while_5_break _ _ labs expr body rv res hit =>
    change op {} "stat_while_5" [labs.val,expr.val,body.val,rv.val,res.val] = _ at code
    obtain ⟨a,_,_,f,eq⟩ := Catch.quint (unwrap r979 code).2
    have ok := (stop_iff (x := res) (labs := labs) ready.state
      (eq.symm ▸ hr) (a.symm ▸ ready.labels.clean)).mp hit
    rw [a,eq] at ok
    rw [ite_eq_left ok]
    change op {} "out_ter" [st.val,op {} "res_normal" [rv.val]] = _
    rw [entry,f,emit_normal ready.state ready.saved]
  | red_stat_while_5_not_break _ _ labs expr body rv res _ miss child =>
    change op {} "stat_while_5" [labs.val,expr.val,body.val,rv.val,res.val] = _ at code
    obtain ⟨a,b,d,f,eq⟩ := Catch.quint (unwrap r979 code).2
    have neg := mt (stop_iff (x := res) (labs := labs) ready.state
      (eq.symm ▸ hr) (a.symm ▸ ready.labels.clean)).mpr miss
    rw [a,eq] at neg
    rw [ite_eq_right neg]
    apply normal_at ready hr
    refine Within.adjust child entry env ?_ rfl
    change op {} "stat_while_6" [labs.val,expr.val,body.val,rv.val,res.val] = _
    rw [a,b,d,f,eq]
    exact node_eq r980 (ready.clean (hr.clean ready.state))

theorem break_test (ready : Ready s c l e p v) (hr : Result s r) :
    Runs cfg s c (checkBreak l e p v r) out ↔ afterContinue cfg s c l e p v r out := by
  unfold afterContinue
  constructor
  · intro run
    obtain ⟨n,tree⟩ := within_iff.mp run
    exact (break_at ready hr tree).erase
  · have code : (F.stat_while_5_5 ready.labs ready.x ready.stmt ready.rv (ready.res hr)).val =
        checkBreak l e p v r := node_eq (k := "stat_while_5") r979 (ready.clean (hr.clean ready.state))
    have guard := stop_iff (x := ready.res hr) (labs := ready.labs) ready.state hr ready.labels.clean
    split
    · next hit =>
      intro eq
      exact Runs.adjust (.red_stat_while_5_break ready.st ready.cx ready.labs ready.x ready.stmt
        ready.rv (ready.res hr) (guard.mpr hit)) rfl rfl code
        ((emit_normal ready.state ready.saved).trans eq.symm)
    · next miss =>
      intro run
      have input : (F.stat_while_6_5 ready.labs ready.x ready.stmt ready.rv (ready.res hr)).val =
          checkNormal l e p v r := node_eq (k := "stat_while_6") r980 (ready.clean (hr.clean ready.state))
      obtain ⟨o,eq,d⟩ := ready.take input ((normal_test ready hr).mpr run)
      exact Runs.adjust (.red_stat_while_5_not_break ready.st ready.cx ready.labs ready.x ready.stmt
        ready.rv (ready.res hr) o (mt guard.mp miss) d) rfl rfl code eq

theorem follows_eq : follows cfg s c l e p v r out =
    (if skip l r then Runs cfg s c (head l e p v) out else afterContinue cfg s c l e p v r out) := by
  unfold follows mode afterContinue afterBreak
  cases skip l r <;> cases stop l r <;> cases ordinary r <;> rfl

theorem followsAt_eq : followsAt cfg n s c l e p v r out =
    (if skip l r then Within cfg n s c (head l e p v) out else afterContinueAt cfg n s c l e p v r out) := by
  unfold followsAt mode afterContinueAt afterBreakAt
  cases skip l r <;> cases stop l r <;> cases ordinary r <;> rfl

theorem followsAt.erase (h : followsAt cfg n s c l e p v r out) : follows cfg s c l e p v r out := by
  unfold followsAt at h
  unfold follows
  cases hm : mode l r <;> rw [hm] at h <;> first | assumption | exact h.erase

theorem followsAt.again (h : followsAt cfg n s c l e p v r out) (selected : mode l r = .again) :
    Within cfg n s c (head l e p v) out := by
  unfold followsAt at h
  rw [selected] at h
  exact h

theorem continue_at (ready : Ready s c l e p v) (hr : Result s r) :
    Within cfg n s c (checkContinue l e p v r) out → followsAt cfg n s c l e p v r out := by
  rw [followsAt_eq]
  rintro ⟨st,cx,x,o,entry,env,code,rfl,d⟩
  unfold checkContinue at code
  rcases d.grow.inspect code (by decide) with b | rule
  · exact False.elim (b.invalid (by rw [code]; rfl))
  change Layer (Control.Bounded cfg n) .stat_while_4 st cx x o at rule
  cases rule with
  | red_stat_while_4_continue _ _ labs expr body rv res _ hit child =>
    change op {} "stat_while_4" [labs.val,expr.val,body.val,rv.val,res.val] = _ at code
    obtain ⟨a,b,d,f,eq⟩ := Catch.quint (unwrap r978 code).2
    have ok := (skip_iff (x := res) (labs := labs) ready.state
      (eq.symm ▸ hr) (a.symm ▸ ready.labels.clean)).mp hit
    rw [a,eq] at ok
    rw [ite_eq_left ok]
    refine Within.adjust child entry env ?_ rfl
    change op {} "stat_while_1" [labs.val,expr.val,body.val,rv.val] = _
    rw [a,b,d,f]
    exact ready.head
  | red_stat_while_4_not_continue _ _ labs expr body rv res _ miss child =>
    change op {} "stat_while_4" [labs.val,expr.val,body.val,rv.val,res.val] = _ at code
    obtain ⟨a,b,d,f,eq⟩ := Catch.quint (unwrap r978 code).2
    have neg := mt (skip_iff (x := res) (labs := labs) ready.state
      (eq.symm ▸ hr) (a.symm ▸ ready.labels.clean)).mpr miss
    rw [a,eq] at neg
    rw [ite_eq_right neg]
    apply break_at ready hr
    refine Within.adjust child entry env ?_ rfl
    change op {} "stat_while_5" [labs.val,expr.val,body.val,rv.val,res.val] = _
    rw [a,b,d,f,eq]
    exact node_eq r979 (ready.clean (hr.clean ready.state))

theorem continue_test (ready : Ready s c l e p v) (hr : Result s r) :
    Runs cfg s c (checkContinue l e p v r) out ↔ follows cfg s c l e p v r out := by
  constructor
  · intro run
    obtain ⟨n,tree⟩ := within_iff.mp run
    exact (continue_at ready hr tree).erase
  · rw [follows_eq]
    have code : (F.stat_while_4_5 ready.labs ready.x ready.stmt ready.rv (ready.res hr)).val =
        checkContinue l e p v r := node_eq (k := "stat_while_4") r978 (ready.clean (hr.clean ready.state))
    have guard := skip_iff (x := ready.res hr) (labs := ready.labs) ready.state hr ready.labels.clean
    split
    · next hit =>
      intro run
      obtain ⟨o,eq,d⟩ := ready.take ready.head run
      exact Runs.adjust (.red_stat_while_4_continue ready.st ready.cx ready.labs ready.x ready.stmt
        ready.rv (ready.res hr) o (guard.mpr hit) d) rfl rfl code eq
    · next miss =>
      intro run
      have input : (F.stat_while_5_5 ready.labs ready.x ready.stmt ready.rv (ready.res hr)).val =
          checkBreak l e p v r := node_eq (k := "stat_while_5") r979 (ready.clean (hr.clean ready.state))
      obtain ⟨o,eq,d⟩ := ready.take input ((break_test ready hr).mpr run)
      exact Runs.adjust (.red_stat_while_4_not_continue ready.st ready.cx ready.labs ready.x ready.stmt
        ready.rv (ready.res hr) o (mt guard.mp miss) d) rfl rfl code eq

end JsProof.JSCert.Typed.Invariant.Loop
