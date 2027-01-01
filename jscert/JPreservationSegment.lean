import JPreservationTrace

/-!
A fragment defined solely by the input registers. Each witness computes
the expected final state and completion. A saved result crossing a normal
finally is well formed in the original state, not assumed well formed in
the new one. Labels are checked for representation, not source visibility.
-/
namespace JsProof.JSCert.Typed.Invariant.Window
open Concrete Total
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

inductive Segment (s c : T) : Ty → T → T → T → Prop where
  | atom {e v} : Atom c e v → Segment s c .t_ext_expr e s (result "normal" v)
  | empty (b : Bool) :
      Segment s c .t_ext_prog (.node "prog_intro" [flag b,nilV]) s (result "normal")
  | debuggerStmt : Segment s c .t_ext_stat (atom "stat_debugger") s (result "normal")
  | stopped {l} : Label l → Segment s c .t_ext_stat (.node "stat_break" [l]) s
      (result "break" emptyRV l)
  | continued {l} : Label l → Segment s c .t_ext_stat (.node "stat_continue" [l]) s
      (result "continue" emptyRV l)
  | returned : Segment s c .t_ext_stat (.node "stat_return" [absent]) s (result "return" undef)
  | returnExpr {e v} : Atom c e v → Segment s c .t_ext_stat (.node "stat_return" [present e]) s
      (result "return" v)
  | throwExpr {e v} : Atom c e v → Segment s c .t_ext_stat (.node "stat_throw" [e]) s
      (result "throw" v)
  | eval {e v} : Atom c e v → Segment s c .t_ext_stat (.node "stat_expr" [e]) s
      (result "normal" v)
  | returnValue {v} : Value s v → Segment s c .t_ext_stat (.node "stat_return_1" [answer s v]) s
      (result "return" v)
  | throwValue {v} : Value s v → Segment s c .t_ext_stat (.node "stat_throw_1" [answer s v]) s
      (result "throw" v)
  | evaluated {v} : Value s v → Segment s c .t_ext_stat (.node "stat_expr_1" [answer s v]) s
      (result "normal" v)
  | resume {t v} : StateOK t → Later s t → Normal t v →
      Segment s c .t_ext_expr (.node "spec_returns" [normalOut t v]) t (result "normal" v)
  | cleanup {t r v} : Result s r → StateOK t → Later s t → Normal t v →
      Segment s c .t_ext_stat (.node "stat_try_5" [r,normalOut t v]) t r

variable {s c e v t r o : T} {a : Ty}

theorem label_source {l : T} (h : Label l) : Source .t_label l := by
  rcases h with rfl | ⟨x,rfl,hx⟩
  · exact .emptyLabel
  · exact .node rfl (.group13 .label_string_1) r303 (.args (.text hx) .noArgs)

theorem reply_code (hs : StateOK s) (h : Value s v) :
    Code s (.reply .t_value) (answer s v) :=
  .reply (.returned hs (.value h)) (Later.refl s)

theorem out_code (ht : StateOK t) (l : Later s t) (h : Normal t v) :
    Code s .t_out (normalOut t v) :=
  .out (.terminated ht (.normal h)) (.inr l)

theorem Segment.code (p : Segment s c a e t r) (hs : StateOK s) : Code s a e := by
  cases p with
  | atom h => exact .expr h.source
  | empty b =>
    exact .prog (.node rfl (.group15 .prog_intro_2) r445 (.args (.flag b) (.args .nil .noArgs)))
  | debuggerStmt => exact .stat (.node rfl (.group28 .stat_debugger_0) r909 .noArgs)
  | stopped h =>
    exact .stat (.node rfl (.group28 .stat_break_1) r907 (.args (label_source h) .noArgs))
  | continued h =>
    exact .stat (.node rfl (.group28 .stat_continue_1) r908 (.args (label_source h) .noArgs))
  | returned =>
    exact .stat (.node rfl (.group29 .stat_return_1) r936 (.args .none .noArgs))
  | returnExpr h =>
    exact .stat (.node rfl (.group29 .stat_return_1) r936 (.args (.some h.source) .noArgs))
  | throwExpr h =>
    exact .stat (.node rfl (.group30 .stat_throw_1) r960 (.args h.source .noArgs))
  | eval h =>
    exact .stat (.node rfl (.group29 .stat_expr_1) r918 (.args h.source .noArgs))
  | returnValue h =>
    exact .node (.group29 .stat_return_1_1) r937 (.args (reply_code hs h) .noArgs)
  | throwValue h =>
    exact .node (.group30 .stat_throw_1_1) r961 (.args (reply_code hs h) .noArgs)
  | evaluated h =>
    exact .node (.group29 .stat_expr_1_1) r919 (.args (reply_code hs h) .noArgs)
  | resume ht l h =>
    exact .node (.group27 .spec_returns_1) r856 (.args (out_code ht l h) .noArgs)
  | cleanup saved ht l h =>
    exact .node (.group30 .stat_try_5_2) r967
      (.args (.result saved) (.args (out_code ht l h) .noArgs))

theorem Segment.post (p : Segment s c a e t r) (hs : StateOK s) (hc : Context s c) :
    StateOK t ∧ Later s t ∧ Result t r := by
  cases p with
  | atom h | eval h => exact ⟨hs,.refl _,.normal (.value (h.value hc))⟩
  | empty | debuggerStmt => exact ⟨hs,.refl _,.normal .empty⟩
  | stopped h => exact ⟨hs,.refl _,.stopped (.inl rfl) h⟩
  | continued h => exact ⟨hs,.refl _,.continued (.inl rfl) h⟩
  | returned => exact ⟨hs,.refl _,.returned (.primitive .undef)⟩
  | returnExpr h => exact ⟨hs,.refl _,.returned (h.value hc)⟩
  | throwExpr h => exact ⟨hs,.refl _,.raised (h.value hc)⟩
  | returnValue h => exact ⟨hs,.refl _,.returned h⟩
  | throwValue h => exact ⟨hs,.refl _,.raised h⟩
  | evaluated h => exact ⟨hs,.refl _,.normal (.value h)⟩
  | resume ht l h => exact ⟨ht,l,.normal h⟩
  | cleanup saved ht l _ => exact ⟨ht,l,saved.later l⟩

theorem Segment.exact (p : Segment s c a e t r) (hs : StateOK s) (hc : Context s c)
    (h : Agrees s c e o) : o = done t r := by
  cases p with
  | atom h' => exact h'.predict hs hc h
  | empty b => exact h hs hc (.program b) rfl
  | debuggerStmt => exact h hs hc .debuggerStmt rfl
  | stopped l => exact h hs hc (.stopped l) rfl
  | continued l => exact h hs hc (.continued l) rfl
  | returned => exact h hs hc .returned rfl
  | returnExpr he => exact h hs hc (.returnExpr he) rfl
  | throwExpr he => exact h hs hc (.throwExpr he) rfl
  | eval he => exact h hs hc (.eval he) rfl
  | @returnValue v hv =>
    have hv' : Value s (asVal v) := by rw [Value_asVal hv]; exact hv
    have got := h hs hc (.returnValue hv') rfl
    rwa [Value_asVal hv] at got
  | @throwValue v hv =>
    have hv' : Value s (asVal v) := by rw [Value_asVal hv]; exact hv
    have got := h hs hc (.throwValue hv') rfl
    rwa [Value_asVal hv] at got
  | @evaluated v hv =>
    have hv' : Value s (asVal v) := by rw [Value_asVal hv]; exact hv
    have got := h hs hc (.evaluated hv') rfl
    rwa [Value_asVal hv] at got
  | resume ht _ n => exact h hs hc (.resume ht n) rfl
  | cleanup saved ht l n => exact h hs hc (.cleanup saved ht l n) rfl


end JsProof.JSCert.Typed.Invariant.Window
