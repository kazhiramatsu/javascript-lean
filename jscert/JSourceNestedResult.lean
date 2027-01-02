import JSourceNestedSlots

/-!
Read back every connection between adjacent calls. The previous
parameter cell and the next arguments[0] both store the same value,
including any input object identity. These witnesses are internal and
may differ between externally equivalent chains.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Nested
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Pipe (Package)
open Script.Global (Expression)
variable {cx : Ctx} {p : Package} {out : Out} {e : E .t_expr}
  {cfg : Input} {st mid after other : St} {caller : Ctx} {recv : E .t_value}
  {ps qs : List Package} {x y z : Flow.Val} {n i : Nat}
  {texts left right : List String}

variable {j : Nat}

def frame (n count j : Nat) := cell (n + 2 * count) j

theorem Evaluated.stage (h : Evaluated cfg st cx n ps x after) (hit : j < ps.length) :
    Slot after.val (frame n ps.length j) (Pipe.apply (ps.take j) x) (Pipe.apply (ps.take (j+1)) x) := by
  obtain ⟨ready,ordered⟩ := h.order
  have live := resident_reverse ordered.loaded.resident
  rw [List.length_reverse,List.reverse_reverse] at live
  have active : Pipe.Active ready Invoke.receiver x :=
    ⟨ordered.loaded.valid,Invoke.undefinedAt _,h.input.argument.later ordered.loaded.growth⟩
  exact slots live active ordered.calls.initial (ordered.calls.ran cx) hit

theorem Evaluated.forwarded (h : Evaluated cfg st cx n ps x after) (hit : j+1 < ps.length) :
    ∃ v : Flow.Val, v = Pipe.apply (ps.take (j+1)) x ∧
      getKey ((getKey (after.val.atN 1) (index (frame n ps.length j))).atN 0) GuardInput.key =
        pair (mode false) (.val v) ∧
      Property.readOwn after.val (ArgObject.addr (frame n ps.length (j+1) + 1))
        (.string (ByteIndex.digits 0)) = some (.fresh v) :=
  ⟨_,rfl,(h.stage (j := j) (by omega)).parameter,(h.stage hit).argument⟩

def Runs (cfg : Input) (st : St) (cx : Ctx) (ps : List Package) (after : St) (y : Flow.Val) :=
  ∃ out, Execution.Derives cfg (.expr st cx (term ps) out) ∧ out.val = DefaultCall.answer after y

theorem Evaluated.iff (h : Evaluated cfg st cx n ps x after) (other : St) (y : Flow.Val) :
    Runs cfg st cx ps other y ↔ other = after ∧ y = Pipe.apply ps x :=
  DefaultCall.observed (e := term ps) h.response other y

theorem Evaluated.all (h : Evaluated cfg st cx n ps x after) (out : Out) :
    Execution.Derives cfg (.expr st cx (term ps) out) ↔
      out.val = DefaultCall.answer after (Pipe.apply ps x) :=
  h.response.iff rfl

theorem Evaluated.ran (h : Evaluated cfg st cx n ps x after) :
    Runs cfg st cx ps after (Pipe.apply ps x) :=
  (h.iff _ _).mpr ⟨rfl,rfl⟩

theorem Evaluated.schedule_iff (h : Evaluated cfg st cx n ps x after) (other : St) (y : Flow.Val) :
    Runs cfg st cx ps other y ↔ Schedule cfg st cx ps x other y := by
  obtain ⟨_,ordered⟩ := h.order
  exact (h.iff _ _).trans (ordered.iff _ _ _).symm

theorem schedule_iff (cfg : Input) (entry : Entry st cx n x) (names : Names ps)
    (other : St) (y : Flow.Val) :
    Runs cfg st cx ps other y ↔ Schedule cfg st cx ps x other y := by
  obtain ⟨_,h⟩ := evaluate cfg entry names
  exact h.schedule_iff other y

end JsProof.JSCert.Source.Nested

#print axioms JsProof.JSCert.Source.Nested.Evaluated.stage
#print axioms JsProof.JSCert.Source.Nested.Evaluated.forwarded
#print axioms JsProof.JSCert.Source.Nested.Evaluated.iff
#print axioms JsProof.JSCert.Source.Nested.Evaluated.all
#print axioms JsProof.JSCert.Source.Nested.Evaluated.ran
#print axioms JsProof.JSCert.Source.Nested.Evaluated.schedule_iff
#print axioms JsProof.JSCert.Source.Nested.schedule_iff
