import JSiteSymbol

/-!
The parser table is external to the corrected relation. An actual syntax
witness is sufficient. The built-in parser with an empty table discharges
the contract outright. No claim that the table is a complete ES parser
or that a stored syntax tree matches its key is needed here.
-/
namespace JsProof.JSCert.Typed.Total.Site
open Concrete
set_option maxRecDepth 17000
set_option maxHeartbeats 3600000
set_option backward.match.sparseCases false
set_option Elab.async false

def ParserOK (cfg : Input) : Prop :=
  ∀ s b p, (s,b,some p) ∈ cfg.parses → p.ok = true

theorem defaultParser : ParserOK {} := by
  intro s b p h
  cases h

theorem sourceParser {cfg : Input}
    (syntaxTree : ∀ s b p, (s,b,some p) ∈ cfg.parses → Invariant.Source .t_prog p) :
    ParserOK cfg := by
  intro s b p h
  exact (syntaxTree s b p h).clean

theorem evalFlagClean {d : E .t_bool} {c : Context} {b : E .t_bool}
    (flagOk : Execution.validEvalFlag d c b) : b.val.ok = true := by
  unfold Execution.validEvalFlag Execution.evalMode at flagOk
  cases hd : d.val.bool? with
  | none => simp [hd] at flagOk
  | some direct =>
    cases hc : (F.execution_ctx_strict_1 c).val.bool? with
    | none => simp [hc] at flagOk
    | some strict =>
      simp [hd,hc] at flagOk
      rw [← flagOk]
      simp [flag,T.ok]

theorem entryClean {cfg : Input} {s b p : T} (valid : ParserOK cfg) (ready : b.ok = true)
    (parsed : parseEntry cfg s b = some (some p)) : p.ok = true := by
  unfold parseEntry at parsed
  split at parsed
  · rename_i s' b' out matched
    cases parsed
    exact valid s' b' p (List.mem_of_find?_eq_some matched)
  · split at parsed
    · cases parsed
      simp [program,ls,T.ok,ready]
    · split at parsed
      · cases parsed
        simp [oneExpr,program,ls,atom,T.ok,ready]
      · split at parsed
        · cases parsed
          simp [oneExpr,program,ls,flag,T.ok,ready]
        · split at parsed
          · simp only [guard] at parsed
            split at parsed <;> simp at parsed
            subst p
            simp [oneExpr,program,ls,num,T.ok,ready]
            cases parsed
          · contradiction

theorem parsedClean {cfg : Input} {s : E .t_string} {d b : E .t_bool}
    {c : Context} {p : Program}
    (table : ParserOK cfg) (parsed : parses cfg s b p) (mode : Execution.validEvalFlag d c b) :
    p.val.ok = true :=
  entryClean table (evalFlagClean mode) parsed

theorem basicEval {s : E .t_string} {d b : E .t_bool} {c : Context} {p : Program}
    (parsed : parses {} s b p) (mode : Execution.validEvalFlag d c b) :
    p.val.ok = true :=
  parsedClean defaultParser parsed mode

theorem evalOperands {d : E .t_bool} {s : E .t_string}
    (h : (F.spec_call_global_eval_1_2 d s).val.ok = true) :
    d.val.ok = true ∧ s.val.ok = true := by
  have parts := inputs "spec_call_global_eval_1" [d.val,(F.value_prim_1 (F.prim_string_1 s)).val] h
  have prim := inputs "value_prim" [(F.prim_string_1 s).val] (first (rest parts))
  exact ⟨first parts, first (inputs "prim_string" [s.val] (first prim))⟩

/-- The parser and the strictness guard alone do not certify their result.
A malformed typed tree can arrive through a table override. This test is
at the guard boundary, without assuming the continuation will succeed. -/
theorem tableCounter :
    ∃ (cfg : Input) (s : E .t_string) (d b : E .t_bool) (c : Context) (p : Program),
      (F.spec_call_global_eval_1_2 d s).val.ok = true ∧
      parses cfg s b p ∧ Execution.validEvalFlag d c b ∧
      (¬ ParserOK cfg) ∧ p.val.ok = false ∧
      (¬ Safe (F.funcbody_intro_2 p s)) ∧ (¬ Safe (F.spec_call_global_eval_2_1 p)) ∧
      ¬ Safe (F.spec_entering_eval_code_3 d (F.funcbody_intro_2 p s) (F.spec_call_global_eval_2_1 p)) := by
  let s := F.lit2
  let b := F.false_0
  let c := F.execution_ctx_initial_1 b
  let p := F.prog_intro_2 Inspection.predicate F.nil_0
  let cfg : Input := ⟨[(s.val,b.val,some p.val)]⟩
  have bad : p.val.ok = false := by
    change (op {} "prog_intro" [Inspection.predicate.val,(@F.nil_0 .t_element).val]).ok = false
    simp [op,Inspection.ko,T.ok]
  have noBody : ¬ Safe (F.funcbody_intro_2 p s) := by
    intro h
    have ok := first (inputs "funcbody_intro" [p.val,s.val] h.2)
    simp [bad] at ok
  have noNext : ¬ Safe (F.spec_call_global_eval_2_1 p) := by
    intro h
    have ok := first (inputs "spec_call_global_eval_2" [p.val] h.2)
    simp [bad] at ok
  have stringOk := (total_prim_string_1 s total_lit2.2).2
  refine ⟨cfg,s,b,b,c,p, (total_spec_call_global_eval_1_2 _ _ total_false_0.2
    (total_value_prim_1 _ stringOk).2).2, ?_, ?_, ?_, bad,noBody,noNext,?_⟩
  · rfl
  · have flagEq : b.val = flag false := falseFlag
    have contextOk : c.val.ok = true :=
      (Invariant.initial_typed_context flagEq).clean Invariant.initial_typed_state
    have strictEq : (F.execution_ctx_strict_1 c).val = flag false := by
      exact Invariant.compute_eq (k:="execution_ctx_strict") (xs:=[c.val]) r189 (by simp [contextOk])
        (by rw [show c.val = _ from Invariant.projection flagEq]; rfl)
    unfold Execution.validEvalFlag Execution.evalMode
    rw [strictEq,flagEq]
    rfl
  · intro table
    have ok := table s.val b.val p.val (List.Mem.head _)
    simp [bad] at ok
  · intro h
    have parts := inputs "spec_entering_eval_code"
      [b.val,(F.funcbody_intro_2 p s).val,(F.spec_call_global_eval_2_1 p).val] h.2
    exact noBody ⟨(F.funcbody_intro_2 p s).property, first (rest parts)⟩

/-- Induction evidence for an earlier child of the *corrected* relation.
For a checked derivation it follows from its visible judgment. -/
structure Previous (cfg : Input) (child : Judgment) : Prop where
  execution : Execution.Derives cfg child
  preservation : Execution.Derives cfg child → Inputs child → Output child

theorem previousCertified {cfg : Input} {j : Judgment} (h : Inspection.Certified cfg j) :
    Previous cfg j := by
  obtain ⟨d,ok⟩ := Inspection.certify h
  refine ⟨d,fun _ _ => ?_⟩
  cases j <;> simp only [defined, Bool.and_eq_true] at ok <;> exact ok.2

theorem previousAnswer {cfg : Input} {j : Judgment} (h : Previous cfg j) (input : Inputs j) :
    Output j := h.preservation h.execution input

end JsProof.JSCert.Typed.Total.Site
