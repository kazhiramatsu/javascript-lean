import JPreservationInspect

/-!
Height is an external measure of finite proof trees. No fuel enters the
definition of the execution relation. The children in each node come
from the actual rule's ordered premises and have strictly smaller height.
-/
namespace JsProof.JSCert.Typed.Invariant.Control
open Concrete Total Window
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

inductive Bounded (cfg : Input) : Nat → Judgment → Prop where
  | step {n j xs} : Execution.Applies cfg j xs → (∀ child ∈ xs, Bounded cfg n child) →
      Bounded cfg (n+1) j

variable {cfg : Input} {j : Judgment} {n m : Nat}

theorem Bounded.erase (h : Bounded cfg n j) : Execution.Derives cfg j := by
  induction h with
  | step rule _ ih => exact .infer rule ih

theorem Bounded.grow (h : Bounded cfg n j) : Bounded cfg (n+1) j := by
  induction h with
  | step rule _ ih => exact .step rule ih

theorem Bounded.le (h : Bounded cfg n j) (bound : n ≤ m) : Bounded cfg m j := by
  induction bound with
  | refl => exact h
  | step _ ih => exact ih.grow

private theorem common (xs : List Judgment)
    (ih : ∀ x ∈ xs, ∃ n, Bounded cfg n x) : ∃ n, ∀ x ∈ xs, Bounded cfg n x := by
  induction xs with
  | nil => exact ⟨0,fun _ mem => False.elim (List.not_mem_nil mem)⟩
  | cons x xs rec =>
    obtain ⟨n,first⟩ := ih x (.head _)
    obtain ⟨m,tail⟩ := rec fun y mem => ih y (.tail x mem)
    refine ⟨max n m,?_⟩
    intro y mem
    cases mem with
    | head => exact first.le (Nat.le_max_left _ _)
    | tail _ rest => exact (tail y rest).le (Nat.le_max_right _ _)

theorem bounded_iff : Execution.Derives cfg j ↔ ∃ n, Bounded cfg n j := by
  constructor
  · intro run
    induction run with
    | @infer j xs step _ ih =>
      obtain ⟨n,all⟩ := common xs ih
      exact ⟨n+1,.step step all⟩
  · rintro ⟨_,run⟩
    exact run.erase

variable {s c p o : T} {st : St} {cx : Ctx} {x : Ext} {out : Out} {k : String} {args : List T}

def Within (cfg : Input) (n : Nat) (s c p o : T) :=
  ∃ (st : St) (cx : Ctx) (x : Ext) (out : Out),
    st.val = s ∧ cx.val = c ∧ x.val = p ∧ out.val = o ∧
    Bounded cfg n (.stat st cx x out)

theorem Within.adjust (run : Bounded cfg n (.stat st cx x out))
    (entry : st.val = s) (ctx : cx.val = c) (code : x.val = p) (post : out.val = o) :
    Within cfg n s c p o := ⟨st,cx,x,out,entry,ctx,code,post,run⟩

theorem Within.erase (h : Within cfg n s c p o) : Runs cfg s c p o := by
  obtain ⟨_,_,_,_,a,b,d,e,h⟩ := h
  exact Runs.adjust h.erase a b d e

theorem Within.zero (h : Within cfg 0 s c p o) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,run⟩ := h
  cases run

theorem within_iff : Runs cfg s c p o ↔ ∃ n, Within cfg n s c p o := by
  constructor
  · rintro ⟨st,cx,x,out,a,b,d,e,run⟩
    obtain ⟨n,h⟩ := bounded_iff.mp run
    exact ⟨n,Within.adjust h a b d e⟩
  · rintro ⟨_,h⟩
    exact h.erase

theorem Bounded.inspect (h : Bounded cfg (n+1) (.stat st cx x out))
    (code : x.val = .node k args) (ne : k ≠ "") :
    Bypass x out ∨ Layer (Bounded cfg n) (tag k) st cx x out := by
  cases h with
  | step rule children =>
    rcases inspect_layer rule children with b | bad | layer
    · exact .inl b
    · rw [code] at bad
      exact False.elim (ne bad)
    · rw [code] at layer
      exact .inr layer

end JsProof.JSCert.Typed.Invariant.Control
