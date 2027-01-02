import JSourcePipeBridge

/-!
Compare closed pipelines of unary stages. A stage introduces a fresh
parameter, receives one value and returns the final parameter. That permits
concatenation of the command lists when calculating *values*. This
calculation is separate from the allocation and execution of each stage.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Pipeline
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Pipe (Package)
variable {cfg : Input} {st mid after other : St} {caller : Ctx} {recv : E .t_value}
  {ps qs : List Package} {x y z : Flow.Val} {n i : Nat}
  {texts left right : List String}

def commands (ps : List Package) := ps.flatMap Package.cmds

def form (ps : List Package) := Param.form (commands ps)

theorem compute_append (p q : List Param.Command) (x : Flow.Val) :
    Param.compute (p ++ q) x = Param.compute q (Param.compute p x) := by
  induction p generalizing x with
  | nil => rfl
  | cons c p ih => exact ih (Param.value c x)

theorem compute (ps : List Package) (x : Flow.Val) :
    Param.compute (commands ps) x = Pipe.apply ps x := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    change Param.compute (p.cmds ++ commands ps) x = Pipe.apply ps (p.output x)
    rw [compute_append,ih,Param.normal]
    rfl

theorem normal (ps : List Package) (x : Flow.Val) :
    Pipe.apply ps x = Param.apply (form ps) x :=
  (compute ps x).symm.trans (Param.normal _ _)

theorem object_iff (ps : List Package) (x : Flow.Val) (i : Nat) :
    Pipe.apply ps x = .object i ↔ form ps = .keep ∧ x = .object i := by
  rw [normal]
  cases form ps with
  | keep => exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
  | constant b => constructor <;> intro h <;> cases h <;> contradiction
  | clear =>
    constructor
    · intro h
      change (if Flow.truth x then Flow.flag false else x) = _ at h
      split at h
      · cases h
      · next off => subst x; exact False.elim (off rfl)
    · intro h
      cases h.1

def probe (ps qs : List Package) :=
  GuardInput.actual (Param.probe (form ps) (form qs))

theorem probe_cases (ps qs : List Package) :
    probe ps qs = .undef ∨ probe ps qs = Flow.flag true := by
  unfold probe
  cases form ps <;> cases form qs <;> first | exact .inl rfl | exact .inr rfl

theorem separates (diff : form ps ≠ form qs) :
    Pipe.apply ps (probe ps qs) ≠ Pipe.apply qs (probe ps qs) := by
  rw [normal,normal]
  exact Param.distinguish _ _ diff

theorem form_iff (ps qs : List Package) :
    form ps = form qs ↔ ∀ x, Pipe.apply ps x = Pipe.apply qs x := by
  constructor
  · intro eq x
    rw [normal,normal,eq]
  · intro all
    apply Decidable.byContradiction
    intro diff
    exact separates diff (all _)

end JsProof.JSCert.Source.Pipeline

#print axioms JsProof.JSCert.Source.Pipeline.compute_append
#print axioms JsProof.JSCert.Source.Pipeline.compute
#print axioms JsProof.JSCert.Source.Pipeline.normal
#print axioms JsProof.JSCert.Source.Pipeline.object_iff
#print axioms JsProof.JSCert.Source.Pipeline.probe_cases
#print axioms JsProof.JSCert.Source.Pipeline.separates
#print axioms JsProof.JSCert.Source.Pipeline.form_iff
