import JSourceCallReader

/-! Exact source correspondence after normalization. Command order and
node boundaries determine the generated export at every call site.
Formatting and quote choices are outside the observations preserved
by this profile. No spelling-based equality is asserted for the
original Function.prototype.toString result. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallReader

open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Control Local
open CallTree (Tree Code)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s src left right : String} {ts rest : Tokens} {q r : Code} {p : Pipe.Package}
  {plan : Surface} {args : List Surface} {fuel : Nat} {cmds : List Param.Command}

def CanonicalArgs (xs : List Code) :=
  arguments (surfaceArgs xs) = CallTree.spellings xs

theorem canonical_call {xs : List Code} :
    Canonical (.call p xs) ↔ p.text = moduleText p.cmds ∧ CanonicalArgs xs := by
  simp only [Canonical,CallTree.raw,surface,modules,Tree.call.injEq,CanonicalArgs]
  rw [eq_comm (a := p.text)]

theorem canonical_cons {xs : List Code} :
    CanonicalArgs (q :: xs) ↔ Canonical q ∧ CanonicalArgs xs := by
  simp only [Canonical,CanonicalArgs,CallTree.spellings,surfaceArgs,arguments,List.cons.injEq]

theorem canonical_all :
    (∀ q, Canonical q ↔ ∀ p ∈ CallTree.terms q, p.text = moduleText p.cmds) ∧
    (∀ xs, CanonicalArgs xs ↔ ∀ p ∈ CallTree.declarations xs, p.text = moduleText p.cmds) := by
  refine CallTree.mutual_induction ?_ ?_ ?_ ?_
  · exact ⟨fun _ _ h => (by cases h),fun _ => rfl⟩
  · intro fn xs ih
    rw [canonical_call,CallTree.terms,List.forall_mem_cons,ih]
  · exact ⟨fun _ _ h => (by cases h),fun _ => rfl⟩
  · intro f xs first more
    rw [canonical_cons,CallTree.declarations,List.forall_mem_append,first,more]

theorem Parsed.function (h : Parsed s q) (mem : p ∈ CallTree.terms q) :
    p.text = moduleText p.cmds ∧ Param.accept p.text = some p.cmds ∧
      Flow.ModuleResult p.text (Param.program p.cmds) [Param.contract (Param.form p.cmds)] :=
  ⟨(canonical_all.1 q).mp h.canonical _ mem,p.accepted,p.moduleResult⟩

theorem Parsed.verified (h : Parsed s q) (someCall : CallTree.terms q ≠ []) :
    Flow.Verified (Pipe.functions 0 (CallTree.terms q)) (Pipe.contracts 0 (CallTree.terms q)) :=
  (CallTree.binding h.parse).2.2.2 someCall

theorem layout (same : lex left = lex right) : read left = read right := by
  rw [read,read,same]

theorem canonical_iff (a : read left = some q) (b : read right = some r) :
    lex left = lex right ↔ q = r := by
  constructor
  · intro tokens
    exact Option.some.inj (a.symm.trans ((layout tokens).trans b))
  · rintro rfl
    exact (read_iff.mp a).tokens.trans (read_iff.mp b).tokens.symm

theorem canonical_source (h : Parsed s q) (same : lex src = lex s) :
    Parsed src q ∧ compile src = compile s := by
  have equal := layout same
  exact ⟨read_iff.mp (equal.trans (read_iff.mpr h)),by rw [compile,compile,equal]⟩

end JsProof.JSCert.Source.CallReader

#print axioms JsProof.JSCert.Source.CallReader.canonical_call
#print axioms JsProof.JSCert.Source.CallReader.canonical_cons
#print axioms JsProof.JSCert.Source.CallReader.canonical_all
#print axioms JsProof.JSCert.Source.CallReader.Parsed.function
#print axioms JsProof.JSCert.Source.CallReader.Parsed.verified
#print axioms JsProof.JSCert.Source.CallReader.layout
#print axioms JsProof.JSCert.Source.CallReader.canonical_iff
#print axioms JsProof.JSCert.Source.CallReader.canonical_source
