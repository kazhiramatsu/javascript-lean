import FlowAnnexClosureCall

/-!
The saved reference remains usable for arbitrarily many invocations.
After the second write to initialBV it no longer contains the function.
This rules out a further indirect call through the transient slot, even
though both successful invocations returned the same string.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexClosureComposition
open Objects Flow.Linear
open AnnexEval (State Home V Form Literal)
open AnnexClosure (Closure)
open GeneratorMeta (num key str ascii)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {p : Closure} {r z : State} {f v : V} {strict : Bool} {alias : Object}


open AnnexClosure (Cells Repeats settled)
variable {s t : Cells} {n : Nat}

def repeatSaved (p : Closure) : Nat → Code Cells Unit
  | 0 => .done ()
  | n+1 => (invoke p .saved).bind fun _ => repeatSaved p n

theorem repeat_iff :
    Trace (repeatSaved p n) s () t ↔ Repeats p n s t := by
  induction n generalizing s with
  | zero =>
    constructor
    · intro h;cases (done_iff.mp h).2;exact .zero
    · intro h;cases h;exact .refl
  | succ n ih =>
    rw [repeatSaved,bind_iff]
    constructor
    · rintro ⟨_,_,one,rest⟩
      have ran := call_iff.mp one
      cases (AnnexClosure.called_result ran).1
      exact .next ran (ih.mp rest)
    · intro h
      cases h with
      | next one rest => exact ⟨_,_,call_iff.mpr one,ih.mpr rest⟩

theorem append {m : Nat} :
    Trace (repeatSaved p (m+n)) s () t ↔
      ∃ u, Trace (repeatSaved p m) s () u ∧ Trace (repeatSaved p n) u () t := by
  induction m generalizing s with
  | zero =>
    rw [Nat.zero_add]
    constructor
    · exact fun h => ⟨_,.refl,h⟩
    · rintro ⟨_,a,b⟩;cases (done_iff.mp a).2;exact b
  | succ m ih =>
    rw [Nat.succ_add,repeatSaved,bind_iff]
    constructor
    · rintro ⟨_,_,one,rest⟩
      obtain ⟨_,mid,last⟩ := ih.mp rest
      exact ⟨_,bind_iff.mpr ⟨_,_,one,mid⟩,last⟩
    · rintro ⟨_,first,last⟩
      obtain ⟨_,_,one,mid⟩ := bind_iff.mp first
      exact ⟨_,_,one,ih.mpr ⟨_,mid,last⟩⟩

theorem stable (p : Closure) (n : Nat) :
    Trace (repeatSaved p n) (settled p) () (settled p) :=
  repeat_iff.mpr (AnnexClosure.stable ..)

theorem every_later (ran : Trace (repeatSaved p (n+2)) s () t) :
    t = settled p ∧ (∀ v u, ¬ Trace (invoke p .initialBV) t v u) ∧
    ∀ m, Trace (repeatSaved p m) t () t := by
  have eq := (AnnexClosure.every_later (repeat_iff.mp ran)).1
  subst t
  exact ⟨rfl,consumed p,stable p⟩

end JsProof.Test262.AnnexClosureComposition
