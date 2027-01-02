import JSourceCallTreeParse

/-! A failed parse always has an offending call site. Rejection can
propagate from an operand even if its value would be discarded. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallTree
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Pipe (Package)
open Script.Global (Expression)
variable {cx : Ctx} {p : Package} {source : String} {out : Out} {e : E .t_expr}
  {cfg : Input} {st mid after other : St} {caller : Ctx} {recv : E .t_value}
  {ps qs : List Package} {x y z : Flow.Val} {n i : Nat}
  {texts left right : List String}

variable {q r : Code} {args more : List Code}
  {left right text : Text} {sources : List Text} {j : Nat}
  {m : Flow.Module} {cs : Flow.Contracts} {s t : Flow.World}

inductive Rejected : Text → Prop where
  | unsupported {src args} : Param.accept src = none → Rejected (.call src args)
  | spelling {src args} : 9007199254740991 < (Nested.utf16 src).length → Rejected (.call src args)
  | arity {src args} : 10^10 < args.length → Rejected (.call src args)
  | operand {src args arg} : arg ∈ args → Rejected arg → Rejected (.call src args)

theorem args_none_iff (sources : List Text) :
    parseArgs sources = none ↔ ∃ arg ∈ sources, parse arg = none := by
  induction sources with
  | nil => simp [parseArgs]
  | cons src rest ih =>
    have h : (∃ arg ∈ src :: rest, parse arg = none) ↔
        parse src = none ∨ ∃ arg ∈ rest, parse arg = none := by
      constructor
      · rintro ⟨arg,mem,bad⟩
        rcases List.mem_cons.mp mem with rfl|hit
        · exact .inl bad
        · exact .inr ⟨_,hit,bad⟩
      · rintro (head|⟨arg,mem,bad⟩)
        · exact ⟨_,.head _,head⟩
        · exact ⟨arg,.tail _ mem,bad⟩
    rw [h,← ih,parseArgs]
    cases parse src <;> cases parseArgs rest <;> simp

theorem call_none_iff (src : String) (args : List Text) :
    parse (.call src args) = none ↔
      read src = none ∨ 10^10 < args.length ∨ parseArgs args = none := by
  rw [parse]
  cases read src <;> cases parseArgs args <;> by_cases h : args.length ≤ 10^10 <;>
    simp [h,← Nat.not_le]

theorem Rejected.none (h : Rejected text) : parse text = none := by
  induction h with
  | unsupported bad => exact (call_none_iff _ _).mpr (.inl ((read_none_iff _).mpr (.inl bad)))
  | spelling bad => exact (call_none_iff _ _).mpr (.inl ((read_none_iff _).mpr (.inr bad)))
  | arity bad => exact (call_none_iff _ _).mpr (.inr (.inl bad))
  | operand mem _ ih =>
    exact (call_none_iff _ _).mpr (.inr (.inr ((args_none_iff _).mpr ⟨_,mem,ih⟩)))

theorem none_iff (text : Text) : parse text = none ↔ Rejected text := by
  refine ⟨?_,Rejected.none⟩
  apply Tree.rec (motive_1 := fun t : Text => parse t = none → Rejected t)
    (motive_2 := fun args => ∀ arg ∈ args, parse arg = none → Rejected arg)
  · intro h; cases h
  · intro src args ih bad
    rcases (call_none_iff _ _).mp bad with failed|large|operand
    · exact ((read_none_iff _).mp failed).elim Rejected.unsupported Rejected.spelling
    · exact .arity large
    · obtain ⟨arg,hit,absent⟩ := (args_none_iff _).mp operand
      exact .operand hit (ih _ hit absent)
  · intro arg mem; cases mem
  · intro a rest head tail arg mem
    rcases List.mem_cons.mp mem with rfl|inside
    · exact head
    · exact tail arg inside

end JsProof.JSCert.Source.CallTree

#print axioms JsProof.JSCert.Source.CallTree.args_none_iff
#print axioms JsProof.JSCert.Source.CallTree.call_none_iff
#print axioms JsProof.JSCert.Source.CallTree.Rejected.none
#print axioms JsProof.JSCert.Source.CallTree.none_iff
