import JPreservationSeriesReady

/-!
For every statement plan, script launch and execution as a block agree
on the complete outcome. The converse builds an actual execution tree.
Finite derivations are excluded when an indispensable step stalls.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Series
open Concrete Total Window Control Sequence Global
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op


variable {cfg : Input} {st : St} {cx : Ctx} {e : ExtProg} {out : Out} {strict : Bool}
  {xs ys : List T} {p s c v t r u q : T}
variable {file : Prog} {raw : List T}


theorem Ready.input (h : Ready file strict xs) (out : Out) :
    InputOK (.javascript file out) := ⟨h.source.clean,h.source⟩

theorem Ready.binding_iff (h : Ready file strict xs) (ok : Entries xs) :
    Execution.Derives cfg (.expr F.state_initial_0 (entry strict) (invoke (prepare file)) out)
      ↔ out = F.out_void_1 F.state_initial_0 :=
  Global.binding_iff cfg initial_scope (entry_root strict) (h.plain ok)

theorem Plan.script_iff (h : Plan cfg F.state_initial_0 (entry strict) xs t r)
    (checked : Ready file strict xs) :
    Execution.Derives cfg (.javascript file out) ↔ out.val = done t r :=
  (checked.begin_iff h.entries).trans (h.execution_iff checked.annotated)

theorem Plan.script_block_iff (h : Plan cfg F.state_initial_0 (entry strict) xs t r)
    (checked : Ready file strict xs) :
    Execution.Derives cfg (.javascript file out) ↔
    Runs cfg F.state_initial_0.val (entry strict).val (block xs) out.val :=
  (checked.begin_iff h.entries).trans (h.block_iff checked.annotated)

theorem Plan.preserved (h : Plan cfg F.state_initial_0 (entry strict) xs t r)
    (checked : Ready file strict xs) (run : Execution.Derives cfg (.javascript file out)) :
    Certified (.javascript file out) F.state_initial_0.val (entry strict).val t r := by
  have good := h.certified ((checked.begin_iff h.entries).mp run) checked.annotated
  exact ⟨checked.input out,good.output,good.exact,good.final,good.context,good.frame,good.result⟩

theorem Plan.script_unique (h : Plan cfg F.state_initial_0 (entry strict) xs t r)
    (checked : Ready file strict xs) :
    ∃ o, Execution.Derives cfg (.javascript file o) ∧
      Certified (.javascript file o) F.state_initial_0.val (entry strict).val t r ∧
      ∀ alt, Execution.Derives cfg (.javascript file alt) → alt = o := by
  have eff := h.asBlock.effect
  let o := terminal ⟨t,eff.typed⟩ r eff.final eff.result
  have run : Execution.Derives cfg (.javascript file o) := (h.script_iff checked).mpr rfl
  exact ⟨o,run,h.preserved checked run,fun _ r => Subtype.ext ((h.script_iff checked).mp r)⟩

theorem Stalled.excludes_script (h : Stalled cfg F.state_initial_0 (entry strict) xs)
    (checked : Ready file strict xs) : ¬Execution.Derives cfg (.javascript file out) :=
  fun run => h.excludes checked.annotated ((checked.begin_iff h.entries).mp run)

structure Alignment (strict : Bool) (raw xs : List T) : Prop where
  entries : Entries raw
  annotation : adjust strict raw = xs
  noVars : NoVars xs

theorem Alignment.nil (strict : Bool) : Alignment strict [] [] :=
  ⟨.nil,rfl,by intro _ h; cases h⟩

theorem Alignment.push (h : Alignment strict raw xs)
    (source : Source .t_stat p) (typed : Has .t_stat p)
    (info : annotate (flag strict) [] p = q) (empty : collectVars q = []) :
    Alignment strict (raw ++ [p]) (xs ++ [q]) := by
  refine ⟨h.entries.push source typed,?_,?_⟩
  · have eq := h.annotation
    unfold adjust at *
    simp [eq,info]
  · intro y member
    rcases List.mem_append.mp member with present | here
    · exact h.noVars y present
    · rw [List.mem_singleton.mp here]
      exact empty

def Alignment.script (h : Alignment strict raw xs) := h.entries.script strict

theorem Alignment.ready (h : Alignment strict raw xs) : Ready h.script strict xs :=
  .of_source h.entries (h.entries.spelling strict) h.annotation h.noVars

end JsProof.JSCert.Typed.Invariant.Script.Series
