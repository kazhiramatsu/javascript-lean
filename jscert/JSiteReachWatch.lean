import JSiteReachLife

/-!
Binding-kind stability over a closed derivation. A saved answer in an
arbitrary intermediate input is constrained by StateOK and Later, so
the global cell is always fixed. To compare other cells we check the
stored answers against the input keys. No child output is assumed.

Source expression, statement and program starts need no extra premise.
-/
namespace JsProof.JSCert.Typed.Reach
open Concrete Total Total.Heap
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

variable {cfg : Input} {g : Judgment} {root s x y l a b d : T} {bit : Bool}

def Compatible (root x : T) : Prop :=
  ∀ y, Within x y → ∀ k i b, OutSelection.plan y.tag = some (k,i,b) →
    ∀ s, Carries b (y.atN i) s → Editing (Watch.all root) s

theorem Retains.watch (p : Retains root s) (cells : Editing (Watch.all root) s) :
    Retains (Watch.all root) s :=
  ⟨p.toProjection,p.supply,fun _ => cells⟩

theorem watchPayload (p : Payload root bit x)
    (cells : ∀ s, Carries bit x s → Editing (Watch.all root) s) :
    Payload (Watch.all root) bit x := by
  cases bit with
  | false =>
    change Outcome root x at p
    rcases p with div|⟨s,r,rfl,keep⟩
    · exact Or.inl div
    · exact Outcome.published (keep.watch (cells _ .terminal))
  | true =>
    change Reply root x at p
    rcases p with ⟨s,v,rfl,keep⟩|⟨o,rfl,done⟩
    · exact Reply.published (keep.watch (cells _ .returned))
    · refine Or.inr ⟨o,rfl,?_⟩
      rcases done with div|⟨s,r,rfl,keep⟩
      · exact Or.inl div
      · exact Outcome.published (keep.watch (cells _ .abrupt))

theorem watchControl (c : Control root x) (cells : Compatible root x) :
    Control (Watch.all root) x := by
  intro y path
  refine ⟨?_,(c _ path).2⟩
  intro k i b hit actual
  exact watchPayload ((c _ path).1 k i b hit actual) (cells y path k i b hit)

theorem watchEntry (ok : Invariant.InputOK g)
    (cells : Compatible (initialState g) (Routing.payload g)) :
    Entry (Watch.all (initialState g)) g := by
  cases g with
  | javascript => rfl
  | _ => exact ⟨Retains.identity _,.inl (watchControl (controlOfInput ok.state rfl ok.code) cells)⟩

/-- The condition concerns only actual stored answers at entry. -/
theorem compatible_iff (ok : Invariant.InputOK g) :
    Compatible (initialState g) (Routing.payload g) ↔ Entry (Watch.all (initialState g)) g := by
  refine ⟨watchEntry ok,?_⟩
  intro entry y path k i b hit s carry
  have proof := entry.control y path k i b hit carry.actual
  exact (carry.kept proof).edits (initialOK ok)

theorem Seen.global (h : Seen cfg g s) (table : NoSymbols.Tables cfg)
    (input : Invariant.InputOK g) : getKey (s.atN 1) globalEnv = envObj (loc 21) no := by
  have state := initialOK input
  obtain ⟨_,a⟩ := state.allocation
  have old := (h.kept table input).edits state globalEnv rfl a.global
  change Edited (getKey ((initialState g).atN 1) globalEnv) _ at old
  rw [state.global] at old
  exact old.cell

theorem Seen.watched (h : Seen cfg g s) (table : NoSymbols.Tables cfg)
    (input : Invariant.InputOK g)
    (entry : Entry (Watch.all (initialState g)) g) : Editing (Watch.all (initialState g)) s := by
  cases h with
  | node path spot =>
    have checked := every table (NoSymbols.ofInput input) entry path
    exact (spot.kept checked.1 checked.2).edits (initialOK input)

theorem Seen.consistent (h : Seen cfg g s) (table : NoSymbols.Tables cfg)
    (input : Invariant.InputOK g)
    (cells : Compatible (initialState g) (Routing.payload g)) : Editing (Watch.all (initialState g)) s :=
  h.watched table input (watchEntry input cells)

theorem consistency_iff (table : NoSymbols.Tables cfg) (input : Invariant.InputOK g)
    (run : Execution.Derives cfg g) :
    Compatible (initialState g) (Routing.payload g) ↔
      ∀ s, Seen cfg g s → Editing (Watch.all (initialState g)) s := by
  constructor
  · exact fun cells _ h => h.consistent table input cells
  · intro all y path k i b hit s carry
    exact all s (.saved (.root run) path hit carry)

theorem Editing.link (h : Editing (Watch.all root) s) (live : Bound (root.atN 1) l)
    (old : getKey (root.atN 1) l = envObj a b) : getKey (s.atN 1) l = envObj a b := by
  have change : Edited (getKey (root.atN 1) l) _ := h l trivial live
  rw [old] at change
  exact change.cell

theorem Editing.record (h : Editing (Watch.all root) s) (live : Bound (root.atN 1) l)
    (old : getKey (root.atN 1) l = envDecl d) : ∃ d', getKey (s.atN 1) l = envDecl d' := by
  have change : Edited (getKey (root.atN 1) l) _ := h l trivial live
  rw [old] at change
  exact change.bindings

variable {initial : State} {ctx : E .t_execution_ctx} {o : E .t_out}

theorem Seen.fromExpr {e : E .t_expr} (h : Seen cfg (.expr initial ctx e o) s)
    (table : NoSymbols.Tables cfg) (input : Invariant.InputOK (.expr initial ctx e o)) :
    Editing (Watch.all initial.val) s :=
  h.watched table input ⟨Retains.identity _,.inl (expression e input.cleanCode)⟩

theorem Seen.fromStat {p : E .t_stat} (h : Seen cfg (.stat initial ctx p o) s)
    (table : NoSymbols.Tables cfg) (input : Invariant.InputOK (.stat initial ctx p o)) :
    Editing (Watch.all initial.val) s :=
  h.watched table input ⟨Retains.identity _,.inl (statement p input.cleanCode)⟩

theorem Seen.fromProg {p : E .t_prog} (h : Seen cfg (.prog initial ctx p o) s)
    (table : NoSymbols.Tables cfg) (input : Invariant.InputOK (.prog initial ctx p o)) :
    Editing (Watch.all initial.val) s :=
  h.watched table input ⟨Retains.identity _,.inl (program p input.cleanCode)⟩

theorem Seen.fromJavascript {p : Program} (h : Seen cfg (.javascript p o) s)
    (parser : ∀ s b x, (s,b,some x) ∈ cfg.parses → Invariant.Source .t_prog x)
    (code : Invariant.Source .t_prog p.val) :
    Editing (Watch.all Concrete.initial) s :=
  h.watched (NoSymbols.sourceTables parser) ⟨code.clean,code⟩ rfl

end JsProof.JSCert.Typed.Reach
