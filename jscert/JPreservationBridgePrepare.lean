import JPreservationBridgeLegacy

/-!
Check both sides of add_infos_prog. The ES5 loop label list acquires
the empty label. The other statements keep their source shape. None
of these bodies contributes a var or function declaration.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

open JsProof.Test262.Completions.Flow (Statement)
open JsProof.Test262.Runtime (Lexeme)
open Total.Heap
open Sequence (Saved)
open Series (Plan)

variable {cfg : Input} {st : St} {cx : Ctx} {n : Nat}


theorem terms_info (xs : Arm) (strict : Bool) :
    (terms xs).map (annotate (flag strict) []) = terms xs ∧
    (terms xs).flatMap collectVars = [] := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih =>
    obtain ⟨same,none⟩ := Series.literal_info strict a.literal
    change (Series.evaluate a.term :: terms xs).map _ = _ ∧
      (Series.evaluate a.term :: terms xs).flatMap _ = []
    rw [List.map_cons,List.flatMap_cons,ih.1,ih.2]
    have prev : terms (a::xs) = Series.evaluate a.term :: terms xs := rfl
    rw [prev]
    simp [Series.evaluate,Series.expr,annotate,collectVars,same,none]

theorem block_info (xs : Arm) (strict : Bool) :
    annotate (flag strict) [] (block xs) = block xs ∧ collectVars (block xs) = [] := by
  obtain ⟨same,none⟩ := terms_info xs strict
  simp [block,Sequence.block,ls,annotate,collectVars,same,none]

theorem opt_info (xs : Option Arm) (strict : Bool) :
    annotate (flag strict) [] (optional xs) = optional xs ∧ collectVars (optional xs) = [] := by
  cases xs with
  | none => simp [optional,absent,atom,annotate,collectVars]
  | some a =>
    obtain ⟨same,none⟩ := block_info a strict
    simp [optional,present,annotate,collectVars,same,none]

theorem Construct.info (p : Construct) (strict : Bool) :
    annotate (flag strict) [] p.raw = p.code ∧ collectVars p.code = [] := by
  unfold raw code
  cases p with
  | choice b a alt =>
    obtain ⟨same,none⟩ := block_info a strict
    obtain ⟨other,noVars⟩ := opt_info alt strict
    unfold flag at same other
    simp [ast,Branch.branch,Global.literal_shape,annotate,collectVars,same,none,other,noVars,flag]
  | idle a =>
    obtain ⟨same,none⟩ := block_info a strict
    unfold flag at same
    simp [ast,Loop.loop,Global.literal_shape,Loop.plain,nilV,ls,emptyLab,atom,annotate,
      collectVars,same,none,flag]
  | stop a =>
    obtain ⟨same,none⟩ := terms_info a strict
    unfold flag at same
    simp [ast,Loop.loop,Global.literal_shape,Loop.plain,Sequence.block,nilV,ls,emptyLab,exit,
      atom,annotate,collectVars,same,none,flag]
  | protect a f =>
    obtain ⟨same,none⟩ := block_info a strict
    obtain ⟨other,noVars⟩ := block_info f strict
    simp [ast,Control.protect,atom,present,absent,annotate,collectVars,same,none,other,noVars]
  | skipped a k h f =>
    obtain ⟨same,none⟩ := block_info a strict
    obtain ⟨other,noVars⟩ := block_info h strict
    obtain ⟨last,noMore⟩ := opt_info f strict
    obtain ⟨u,name,_⟩ := k.valid
    simp [ast,Catch.recover,Catch.arm,name,present,pair,units,annotate,collectVars,
      same,none,other,noVars,last,noMore]
  | caught r k h f =>
    obtain ⟨same,none⟩ := Series.literal_info strict r.literal
    obtain ⟨other,noVars⟩ := block_info h strict
    obtain ⟨last,noMore⟩ := opt_info f strict
    obtain ⟨u,name,_⟩ := k.valid
    simp [ast,Catch.recover,Catch.arm,name,present,pair,units,Series.raise,Series.expr,
      Sequence.block,ls,annotate,collectVars,same,none,other,noVars,last,noMore]

theorem raw_loop {p : T} (guard : Bool) (src : Source .t_stat p) (typed : Has .t_stat p) :
    Loop.Program nilV (Branch.literal guard).val p :=
  ⟨.nil,(Branch.boolean_atom nilV guard).source,src,
   Global.nil_eq (α := .t_label) ▸ (@F.nil_0 .t_label).property,
   (Branch.literal guard).property,typed⟩

theorem Construct.input_code (p : Construct) (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK st.val) (hc : Context st.val cx.val) (alloc : Allocation st.val n) :
    Source .t_stat p.raw ∧ Has .t_stat p.raw := by
  have checked := p.effect (st := st) (cx := cx) bridge hs hc alloc
  cases p with
  | idle a =>
    have body := arm_effect (st := st) (cx := cx) bridge hs hc a
    have loop := raw_loop false body.source body.statement
    exact ⟨loop.source,loop.typed⟩
  | stop a =>
    have body := break_effect (st := st) (cx := cx) bridge hs hc a
    have loop := raw_loop true body.source body.statement
    exact ⟨loop.source,loop.typed⟩
  | _ => exact ⟨checked.source,checked.statement⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison
