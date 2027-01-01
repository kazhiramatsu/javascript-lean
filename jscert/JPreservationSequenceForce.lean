import JPreservationSequenceCode
import JPreservationSequenceLast

/-!
Invert empty and non-empty lists independently of the results of any
children. A normal prefix selects the next statement. A different
completion only requires the syntax of the remaining statement.
-/
namespace JsProof.JSCert.Typed.Invariant.Sequence
open Concrete Total Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

structure Block (cfg : Input) (s c : T) (xs : List T) (t r : T) : Prop where
  syntaxOK : Source (.seq .t_stat) (ls xs)
  typed : Has (.seq .t_stat) (ls xs)
  effect : Effect cfg s c (block xs) t r

inductive Last (cfg : Input) (t c : T) : T → T → T → T → Prop where
  | evaluate {v p u q} : Saved t v → Effect cfg t c p u q →
      Last cfg t c (result "normal" v) p u (fill v q)
  | skip {r p} : Abrupt r → Source .t_stat p → Has .t_stat p → Last cfg t c r p t r

variable {cfg : Input} {s t u c p r q : T} {xs : List T}

theorem Last.source (h : Last cfg t c r p u q) : Source .t_stat p := by
  cases h with
  | evaluate _ eff => exact eff.source
  | skip _ src _ => exact src

theorem Last.typed (h : Last cfg t c r p u q) : Has .t_stat p := by
  cases h with
  | evaluate _ eff => exact eff.statement
  | skip _ _ typed => exact typed

theorem Last.closed (h : Last cfg t c r p u q) (state : StateOK t) (typed : Has .t_state t)
    (complete : Result t r) : StateOK u ∧ Has .t_state u ∧ Later t u ∧ Result u q := by
  cases h with
  | skip => exact ⟨state,typed,.refl _,complete⟩
  | evaluate saved next =>
    exact ⟨next.final,next.typed,next.frame,preserve (saved.later next.frame) next.result⟩

theorem Last.forced (h : Last cfg t c r p u q) :
    Forces cfg s c (.node "stat_block_1" [done t r,p]) (done u q) := by
  cases h with
  | skip abrupt _ _ => exact bypass_rest abrupt
  | evaluate saved next => exact continue_forced saved next

theorem empty_forced (state : StateOK s) :
    Forces cfg s c (block []) (normalOut s emptyRV) := by
  intro actual run
  obtain ⟨st,cx,e,o,entry,_,code,rfl,d⟩ := run
  unfold block at code
  rcases reveal d code (by decide) with b | step
  · exact False.elim (b.invalid (by rw [code]; rfl))
  change Clause cfg .stat_block st cx e o at step
  cases step with
  | red_stat_block_nil =>
    change op {} "out_ter" [st.val,op {} "res_normal" [F.resvalue_empty_0.val]] = _
    have empty : F.resvalue_empty_0.val = emptyRV :=
      node_eq (k := "resvalue_empty") (xs := []) r482 rfl
    rw [entry,empty]
    exact emit_normal state .empty
  | red_stat_block_cons _ _ stmt front _ _ _ _ =>
    change op {} "stat_block" [(F.sym41 front (F.sym47 stmt F.nil_0)).val] = _ at code
    obtain ⟨_,_,eq⟩ := read_append (front := front) (last := stmt) (singleton (unwrap r904 code).2)
    exact False.elim (no_snoc eq.symm)

theorem snoc_forced (before : Block cfg s c xs t r) (last : Last cfg t c r p u q) :
    Forces cfg s c (block (xs ++ [p])) (done u q) := by
  intro actual run
  obtain ⟨st,cx,e,o,entry,ctx,code,rfl,d⟩ := run
  unfold block at code
  rcases reveal d code (by decide) with b | step
  · exact False.elim (b.invalid (by rw [code]; rfl))
  change Clause cfg .stat_block st cx e o at step
  cases step with
  | red_stat_block_nil =>
    change op {} "stat_block" [(F.nil_0 (a := .t_stat)).val] = _ at code
    have eq := singleton (unwrap r904 code).2
    rw [nil_list] at eq
    exact False.elim (no_snoc (T.node.inj eq.symm).2)
  | red_stat_block_cons _ _ stmt front prior _ earlier next =>
    change op {} "stat_block" [(F.sym41 front (F.sym47 stmt F.nil_0)).val] = _ at code
    obtain ⟨ys,same,eq⟩ := read_append (front := front) (last := stmt) (singleton (unwrap r904 code).2)
    obtain ⟨rfl,ep⟩ := snoc_inj eq
    have out := before.effect.force (Runs.adjust earlier entry ctx
      (block_code same before.syntaxOK) rfl)
    apply last.forced (s := s)
    apply Runs.adjust next entry ctx _ rfl
    change op {} "stat_block_1" [prior.val,stmt.val] = _
    rw [out,← ep]
    exact node_eq r905 (both_ok
      (Outcome.clean (.terminated before.effect.final before.effect.result)) last.source.clean)

end JsProof.JSCert.Typed.Invariant.Sequence
