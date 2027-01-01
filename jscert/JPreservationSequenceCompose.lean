import JPreservationSequenceForce

/-!
Constructive existence for the empty block and extension by one
statement. The skip branch constructs no evaluation of the statement.
-/
namespace JsProof.JSCert.Typed.Invariant.Sequence
open Concrete Total Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

variable {cfg : Input} {s t u c p v r q : T} {xs : List T}

theorem Block.empty (cfg : Input) (st : St) (cx : Ctx)
    (state : StateOK st.val) (context : Context st.val cx.val) :
    Block cfg st.val cx.val [] st.val (result "normal") := by
  have src : Source (.seq .t_stat) (ls []) := .nil
  have code := block_code nil_list src
  have run := Execution.Derives.red_stat_block_nil (cfg := cfg) st cx
  have witness := Runs.adjust run rfl rfl code rfl
  have forced : Forces cfg st.val cx.val (block []) (done st.val (result "normal")) :=
    empty_forced state
  exact ⟨src,nil_list ▸ (F.nil_0 (a := .t_stat)).property,
    state,context,block_source src,code ▸ (F.stat_block_1 F.nil_0).property,
    state,st.property,.refl _,.normal .empty,(forced witness) ▸ witness,forced⟩

theorem Last.admits (entry mid : St) (cx : Ctx) (stmt : Stmt) (prior : Out)
    (h : Last cfg mid.val cx.val r stmt.val u q) (state : StateOK mid.val)
    (complete : Result mid.val r) (doneBefore : prior.val = done mid.val r) :
    ∃ out, Execution.Derives cfg (.stat entry cx (F.stat_block_1_2 prior stmt) out) := by
  cases h with
  | skip abrupt src _ =>
    have ok : prior.val.ok = true := doneBefore.symm ▸ Outcome.clean (.terminated state complete)
    let step := F.stat_block_1_2 prior stmt
    have code : step.val = .node "stat_block_1" [prior.val,stmt.val] :=
      node_eq (k := "stat_block_1") r905 (both_ok ok src.clean)
    have clean : step.val.ok = true := by rw [code,T.ok]; exact both_ok ok src.clean
    exact ⟨prior,propagate cfg entry cx clean state complete doneBefore abrupt
      (by rw [code]; rfl) (by rw [code]; rfl)
      (by rw [code]; exact (by decide : "stat_block_1" ≠ "stat_try_1" ∧ "stat_block_1" ≠ "stat_for_5"))⟩
  | @evaluate value _ _ result saved eff =>
    let slot : E .t_resvalue := ⟨value,saved.normal.typed state⟩
    have same : prior = F.out_ter_2 mid slot :=
      Subtype.ext (doneBefore.trans (emit_normal state saved.normal).symm)
    let post : St := ⟨u,eff.typed⟩
    let record : E .t_res := ⟨result,eff.result.typed eff.final⟩
    have run : Execution.Derives cfg (.stat mid cx stmt (F.out_ter_2 post record)) := by
      apply Runs.typed
      change Runs cfg mid.val cx.val stmt.val (op {} "out_ter" [u,result])
      rw [emit eff.final eff.result]
      exact eff.witness
    obtain ⟨o,next⟩ := merge_exists cfg mid post cx record slot
    rw [same]
    exact ⟨o,.red_stat_block_1 _ _ _ _ _ _ _ run next⟩

theorem Block.snoc (before : Block cfg s c xs t r) (last : Last cfg t c r p u q) :
    Block cfg s c (xs ++ [p]) u q := by
  let st : St := ⟨s,before.effect.origin.1⟩
  let cx : Ctx := ⟨c,before.effect.origin.2⟩
  let mid : St := ⟨t,before.effect.typed⟩
  let front : Statements := ⟨ls xs,before.typed⟩
  let stmt : Stmt := ⟨p,last.typed⟩
  let saved := terminal mid r before.effect.final before.effect.result
  have earlier : Execution.Derives cfg (.stat st cx (F.stat_block_1 front) saved) := by
    apply Runs.typed
    change Runs cfg s c (F.stat_block_1 front).val (done t r)
    rw [block_code (code := front) rfl before.syntaxOK]
    exact before.effect.witness
  obtain ⟨out,proceed⟩ := Last.admits st mid cx stmt saved last before.effect.final
    before.effect.result rfl
  let items := F.sym41 front (F.sym47 stmt F.nil_0)
  have append : items.val = ls (xs ++ [p]) :=
    append_code (front := front) (last := stmt) rfl before.syntaxOK last.source
  have source := list_source before.syntaxOK last.source
  have code := block_code (code := items) append source
  have proof := Execution.Derives.red_stat_block_cons st cx stmt front saved out earlier proceed
  have witness := Runs.adjust proof rfl rfl code rfl
  have forced : Forces cfg s c (block (xs ++ [p])) (done u q) := snoc_forced before last
  obtain ⟨final,typed,frame,post⟩ := last.closed before.effect.final before.effect.typed
    before.effect.result
  exact ⟨source,append ▸ items.property,before.effect.state,before.effect.context,block_source source,
    code ▸ (F.stat_block_1 items).property,final,typed,before.effect.frame.trans frame,
    post,(forced witness) ▸ witness,forced⟩

theorem Block.then_do (before : Block cfg s c xs t (result "normal" v))
    (old : Saved t v) (next : Effect cfg t c p u q) :
    Block cfg s c (xs ++ [p]) u (fill v q) :=
  before.snoc (.evaluate old next)

theorem Block.stop (before : Block cfg s c xs t r) (exit : Abrupt r)
    (source : Source .t_stat p) (typed : Has .t_stat p) :
    Block cfg s c (xs ++ [p]) t r :=
  before.snoc (.skip exit source typed)

theorem empty_fill (latest : Result s r) : fill emptyRV r = r := by
  unfold fill
  split
  · next hit =>
    have eq := (T.beq_iff _ _).mp hit
    rw [← eq]
    cases latest <;> rfl
  · rfl

theorem singleton_block (eff : Effect cfg s c p t r) : Block cfg s c [p] t r := by
  let st : St := ⟨s,eff.origin.1⟩
  let cx : Ctx := ⟨c,eff.origin.2⟩
  have base := Block.empty cfg st cx eff.state eff.context
  have h := base.then_do (Or.inl rfl) eff
  rw [empty_fill eff.result] at h
  exact h

theorem Block.unreachable (before : Block cfg s c xs t r) (exit : Abrupt r)
    (rest : List Stmt) (valid : ∀ item ∈ rest, Source .t_stat item.val) :
    Block cfg s c (xs ++ rest.map Subtype.val) t r := by
  induction rest generalizing xs with
  | nil => simpa using before
  | cons front rest ih =>
    have step := before.stop exit (valid front (.head _)) front.property
    have more := ih step (fun item mem => valid item (.tail _ mem))
    simpa using more

end JsProof.JSCert.Typed.Invariant.Sequence
