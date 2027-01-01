import JPreservationSeriesRecords

/-!
A suffix consisting of arbitrary literal catches is a stateful normal
completion with an empty value. Reuse the statement-list composition
rule to show what is saved across it and when it is skipped entirely.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Series
open Concrete Total Total.Heap Window Control Sequence Global
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op


variable {cfg : Input} {st mid : St} {cx : Ctx} {n : Nat} {strict : Bool}
  {xs ys raw : List T} {v r u t q : T}

theorem Plan.group (front : Plan cfg st cx xs mid.val (result "normal" v))
    (prior : Saved mid.val v) (back : Plan cfg mid cx ys u q)
    {flat grouped : ExtProg} {out : Out} {b b' : Bool}
    (code : flat.val = top b (xs ++ ys))
    (group : grouped.val = top b' (xs ++ [block ys])) :
    Execution.Derives cfg (.prog st cx flat out) ↔
    Execution.Derives cfg (.prog st cx grouped out) :=
  ((front.append prior back).execution_iff code).trans
    ((front.next prior back.asBlock.effect).execution_iff group).symm

def bodies (bs : List Handler) := bs.map Handler.code

theorem bodies_valid (bs : List Handler) : SyntaxOK (bodies bs) := by
  intro t mem
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨b.source,b.typed⟩

theorem Alignment.sequence (h : Alignment strict raw xs) (bs : List Handler) :
    Alignment strict (raw ++ bodies bs) (xs ++ bodies bs) := by
  induction bs generalizing raw xs with
  | nil => simpa only [bodies,List.map_nil,List.append_nil] using h
  | cons b bs ih =>
    have step := ih (h.handle b)
    rw [List.append_assoc,List.append_assoc] at step
    exact step

theorem handlers_plan (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK st.val) (hc : Context st.val cx.val)
    (alloc : Allocation st.val n) (bs : List Handler) :
    Plan cfg st cx (bodies bs) (install st.val n bs) (result "normal") := by
  induction bs generalizing st n with
  | nil => exact .begin hs hc
  | cons b bs ih =>
    have step := b.effect bridge hs hc alloc
    let after : St := ⟨_,step.typed⟩
    have more := ih (st := after) (n := n+1) step.final (hc.later step.frame) (alloc.env_step _)
    have h := (Plan.first (st := st) (cx := cx) step).append (Or.inl rfl) more
    rw [empty_fill more.asBlock.effect.result] at h
    exact h

theorem Plan.handled (front : Plan cfg st cx xs mid.val (result "normal" v))
    (bridge : Projects (Execution.Derives cfg)) (prior : Saved mid.val v)
    (alloc : Allocation mid.val n) (bs : List Handler) :
    Plan cfg st cx (xs ++ bodies bs) (install mid.val n bs) (result "normal" v) := by
  have prefixEffect := front.asBlock.effect
  have more := handlers_plan (st := mid) (cx := cx) bridge prefixEffect.final
    (prefixEffect.context.later prefixEffect.frame) alloc bs
  have h := front.append prior more
  rw [filled (prior.later more.asBlock.effect.frame)] at h
  exact h

theorem Plan.skip_handlers (h : Plan cfg st cx xs t r) (exit : Abrupt r) (bs : List Handler) :
    Plan cfg st cx (xs ++ bodies bs) t r :=
  h.skip exit (bodies_valid bs)

end JsProof.JSCert.Typed.Invariant.Script.Series
