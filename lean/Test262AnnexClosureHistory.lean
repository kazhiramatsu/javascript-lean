import Test262AnnexClosureBody

/-!
After exactly one call the initialBV slot still holds the function. Reading this slot for a second call succeeds even though the call replaces the slot with a Number. The persistent variable alias remains callable for every finite number of future calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexClosure
open AnnexEval (V)
open GeneratorMeta (repack unpack)

def fresh (p : Closure) : Cells := ⟨p.self,.undef,.undef⟩
def once (p : Closure) : Cells := ⟨p.assigned,p.self,p.assigned⟩
def settled (p : Closure) : Cells := ⟨p.assigned,p.assigned,p.assigned⟩

theorem first (p : Closure) :
    call p .original (fresh p) = some (p.output,once p) :=
  call_post (s := fresh p) (published_self p)

theorem via_snapshot (p : Closure) :
    call p .initialBV (once p) = some (p.output,settled p) :=
  call_post (s := once p) rfl

theorem consumed (p : Closure) (out) : ¬Called p .initialBV (settled p) out := by
  intro called
  exact different p (Option.some.inj called.reference).symm

theorem via_saved (p : Closure) (s : Cells) :
    call p .saved s = some (p.output,updated p s) :=
  call_post (alias p)

theorem called_result {p dest s r t} (ok : Called p dest s (r,t)) :
    r = p.output ∧ t = updated p s := by
  have eq := Option.some.inj ((call_iff.mpr ok).symm.trans (call_post ok.reference))
  exact Prod.mk.inj eq

/-- Repeated calls after the procedure frame has gone are not bounded by
the concrete observation. Only the persistent alias is used here. -/
inductive Repeats (p : Closure) : Nat → Cells → Cells → Prop where
  | zero : Repeats p 0 s s
  | next : Called p .saved s (p.output,u) → Repeats p n u t → Repeats p (n+1) s t

theorem stable (p : Closure) (n : Nat) : Repeats p n (settled p) (settled p) := by
  induction n with
  | zero => exact .zero
  | succ n ih => exact .next (call_iff.mp (via_saved p (settled p))) ih

theorem twice (p n s) : Repeats p (n+2) s (settled p) :=
  .next (call_iff.mp (via_saved p s)) (.next
    (call_iff.mp (via_saved p (updated p s))) (stable p n))

theorem Repeats.unique {p n s t u}
    (a : Repeats p n s t) (b : Repeats p n s u) : t = u := by
  induction a generalizing u with
  | zero => cases b;rfl
  | next hit _ ih =>
    cases b with
    | next hit2 rest =>
      have eq := (called_result hit).2.trans (called_result hit2).2.symm
      cases eq
      exact ih rest

theorem every_later {p n s t} (run : Repeats p (n+2) s t) :
    t = settled p ∧ (∀ out, ¬Called p .initialBV t out) ∧
      ∀ k, Repeats p k t t := by
  have eq := run.unique (twice p n s)
  subst t
  exact ⟨rfl,consumed p,stable p⟩

end JsProof.Test262.AnnexClosure
