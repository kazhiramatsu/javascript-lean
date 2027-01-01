import JSiteCallerExamples

/-!
The label, loop, try, switch, call and eval guards in JsPrettyInterm.v
1618–1672 inspect a completion only in the terminating case. The two
for continuations take a result rather than an outcome. They intercept
independently of outAt. We preserve this distinction even for raw terms.
-/
namespace JsProof.JSCert.Typed.Interception
open Concrete Total Invariant ReferenceCases
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option backward.match.sparseCases false
set_option Elab.async false

/-- The former field expressions with the unmodified branch table. -/
def legacy (x : T) : Bool :=
  let o := (outAt x).orElseV absent
  let r := o.atN 1
  catchesResult x (o.tag == "out_ter") (r.atN 0).tag (r.atN 2)

theorem noRecord (x : T) (term : Bool) :
    catchesResult x term "" absent = catchesResult x term "" (.fault "index") := by
  unfold catchesResult
  dsimp only
  split <;> rfl

theorem sameDispatch (x o : T) :
    catchesResult x (o.tag == "out_ter") (catchFields o).1 (catchFields o).2 =
      catchesResult x (o.tag == "out_ter") ((o.atN 1).atN 0).tag ((o.atN 1).atN 2) := by
  cases eq : o.args[1]? with
  | none =>
    have old : o.atN 1 = .fault "index" := by rw [T.atN,eq]; rfl
    have current : catchFields o = ("",absent) := by rw [catchFields,eq]
    rw [old,current]
    exact noRecord _ _
  | some r =>
    have old : o.atN 1 = r := by rw [T.atN,eq]; rfl
    have current : catchFields o = ((r.atN 0).tag,r.atN 2) := by rw [catchFields,eq]
    rw [old,current]

theorem preserved (x : T) : caught x = legacy x :=
  sameDispatch x ((outAt x).orElseV absent)

theorem allGuards (x : T) :
    control "abort_intercepted_prog" [x] = some (flag (legacy x)) ∧
    control "abort_intercepted_stat" [x] = some (flag (legacy x)) ∧
    control "abort_intercepted_expr" [x] = some (flag (legacy x)) ∧
    control "abort_intercepted_spec" [x] = some no := by
  rw [← preserved]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- On valid outcomes, every projection of a stored result is in range
and gives a clean value. On divergence no projection is attempted. -/
theorem fields {o : T} (valid : Invariant.Outcome o) :
    (o.args[1]? = none ∧ catchFields o = ("",absent)) ∨
    (∃ r, o.args[1]? = some r ∧ 2 < r.args.length ∧
      (r.atN 0).ok = true ∧ (r.atN 2).ok = true ∧
      catchFields o = ((r.atN 0).tag,r.atN 2)) := by
  cases valid with
  | diverged => exact .inl ⟨rfl,rfl⟩
  | @terminated s r heap result =>
    have width : 2 < r.args.length := by cases result <;> exact Nat.lt_succ_self 2
    exact .inr ⟨r,rfl,width,okAt (result.clean heap) (by omega),okAt (result.clean heap) width,rfl⟩

theorem absentFields :
    catchFields absent = ("",absent) ∧ catchFields (atom "out_div") = ("",absent) :=
  ⟨rfl,rfl⟩

theorem forCases (xs : List T) :
    caught (.node "stat_for_6" xs) = true ∧ caught (.node "stat_for_7" xs) = true :=
  ⟨rfl,rfl⟩

theorem tryCases (prior last s r fin : T) :
    compute {} "abort_intercepted_stat" [.node "stat_try_5" [prior,last]] = some no ∧
    compute {} "abort_intercepted_stat" [.node "stat_try_3" [.node "out_ter" [s,r],fin]] = some yes ∧
    caught (.node "stat_try_3" [atom "out_div",fin]) = false := ⟨rfl,rfl,rfl⟩

theorem branches (s : T) :
    caught (.node "stat_label_1" [emptyLab,.node "out_ter" [s,result "break"]]) = true ∧
    caught (.node "stat_label_1" [emptyLab,.node "out_ter" [s,result "continue"]]) = false ∧
    caught (.node "stat_try_1" [.node "out_ter" [s,result "throw" undef],present nilV,absent]) = true ∧
    caught (.node "spec_call_default_3" [.node "out_ter" [s,result "return" undef]]) = true ∧
    caught (.node "stat_switch_2" [.node "out_ter" [s,result "break"],ls [emptyLab]]) = true ∧
    caught (.node "stat_switch_2" [.node "out_ter" [s,result "break"],ls []]) = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def diverges : E .t_out := ⟨atom "out_div",.diverge⟩
def label := F.label_string_1 CallerSite.key
def labeled := F.stat_label_1_2 label diverges

theorem labelForm : label.val = .node "label_string" [CallerSite.key.val] :=
  node_eq (k:="label_string") (xs:=[CallerSite.key.val]) r303
    (by simp [CallerSite.callerKey.clean])

theorem divergenceClean : diverges.val.ok = true := goodAtom _

theorem labeledForm : labeled.val = .node "stat_label_1" [label.val,diverges.val] :=
  node_eq (k:="stat_label_1") (xs:=[label.val,diverges.val]) r935
    (by simp [labelForm,T.ok,CallerSite.callerKey.clean,divergenceClean])

theorem oldIndex :
    outAt labeled.val = present diverges.val ∧
    diverges.val.atN 1 = .fault "index" ∧
    (diverges.val.atN 1).atN 0 = .fault "index" ∧
    legacy labeled.val = false ∧ diverges.val.args[1]? = none ∧
    catchFields diverges.val = ("",absent) ∧ caught labeled.val = false := by
  rw [labeledForm]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- One valid intermediate rule instance. There is no assumption that
an arbitrary JavaScript program reaches this continuation. -/
theorem propagation (cfg : Input) {s : State} {c : Typed.Context}
    (hs : StateOK s.val) (hc : Invariant.Context s.val c.val) :
    let j := Judgment.stat s c labeled diverges
    InputOK j ∧ Checked cfg j ∧ Execution.Derives cfg j ∧ OutputOK j := by
  have lab : Code s.val .t_label label.val := by
    rw [labelForm]
    exact .source (.node rfl (.group13 .label_string_1) r303
      (.args (.text CallerSite.callerKey) .noArgs))
  have code : Code s.val .t_ext_stat labeled.val := by
    rw [labeledForm]
    exact .node (.group29 .stat_label_1_2) r935
      (.args lab (.args (.out .diverged (.inl rfl)) .noArgs))
  have ok := entered hs hc code
  have out : Invariant.Outcome diverges.val := .diverged
  have d : defined (.stat s c labeled diverges) = true := by
    simp [defined,hs.clean,ok.cleanContext,ok.cleanCode,out.clean]
  have exposed : F.out_of_ext_stat_1 labeled = F.Some_1 diverges := by
    apply Subtype.ext
    change op {} "out_of_ext_stat" [labeled.val] = op {} "Some" [diverges.val]
    rw [node_eq (xs:=[diverges.val]) r70 (by simp [divergenceClean])]
    apply compute_eq r378 (by simp [ok.cleanCode])
    exact congrArg some oldIndex.1
  have stop : holds (F.abort_1 diverges) :=
    compute_eq (k:="abort") (xs:=[diverges.val]) r74 (by simp [divergenceClean]) rfl
  have neg : ¬ holds (F.abort_intercepted_stat_1 labeled) := by
    have noHit : op {} "abort_intercepted_stat" [labeled.val] = no := by
      apply compute_eq r78 (by simp [ok.cleanCode])
      rw [labeledForm]
      rfl
    intro bad
    exact (show no ≠ yes from nofun) (noHit.symm.trans bad)
  have can : Execution.canPropagate labeled := by
    unfold Execution.canPropagate
    rw [labeledForm]
    rintro (h | h)
    · exact (by decide : ("stat_label_1" : String) ≠ "stat_try_1") h.1
    · exact (by decide : ("stat_label_1" : String) ≠ "stat_for_5") h.1
  exact ⟨ok,.infer d (.useFamily00 (.red_stat_abort s c labeled diverges
    exposed stop neg)) (by simp),
    .infer (.useFamily00 (.red_stat_abort s c labeled diverges
      exposed stop neg can)) (by simp),out.clean,out⟩

end JsProof.JSCert.Typed.Interception
