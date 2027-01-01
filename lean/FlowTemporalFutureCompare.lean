import FlowTemporalFutureFailure
import FlowTemporalFutureEntry
import FlowTemporalInvalidCompare

/-!
Comparison may reject either operand. Only a failure on the second
operand allocates a converted copy of its predecessor. Other operations
must proceed directly to their sole offending operand.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFutureComposition
open Objects Objects.Temporal TemporalFuture
open TemporalInvalid (Realm Ready)
open GeneratorMeta (V key ascii)
open Values (Text Number)
open TemporalConstruct (Input Literal)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff bind_iff
  checkAt checkAt_iff path path_iff binding binding_iff)
open TemporalInvalidComposition (test_step)
open Flow (Runs)
variable {S : Type} {w t u z h : World S} {r : Realm} {p : TemporalFuture.Program}
  {strict : Bool} {sys : Machine S} {i j k n m : Nat} {global : Object}
  {x : Text} {args : List V} {f : Family} {v : Payload} {env : CalendarId.Host}
variable {trial : Trial} {item : Argument} {first : Bool} {op : TemporalFuture.Op}
   {l d : List Literal} {field : Bool} {trials : List Trial} {xs : List Text}


open TemporalInvalidComposition (ready ready_iff prior prior_iff)
def before (r : Realm) (p : TemporalFuture.Program) (i : ObjectId) (first : Bool) : Code S Unit :=
  if p.op = .compare then seq (ready r p.family i) (prior r i first)
  else ensure first

theorem before_iff : Runs sys (before r p i first) w () t ↔
    (p.op = .compare → Ready r w p.family i ∧ TemporalInvalid.BeforeString r w i first t) ∧
    (p.op ≠ .compare → t = w ∧ first = true) := by
  unfold before
  by_cases eq : p.op = .compare
  · rw [ite_eq_left eq,seq_iff]
    constructor
    · rintro ⟨_,ready,rest⟩
      obtain ⟨ok,rfl⟩ := ready_iff.mp ready
      exact ⟨fun _ => ⟨ok,(prior_iff ok).mp rest⟩,fun no => False.elim (no eq)⟩
    · rintro ⟨yes,_⟩
      obtain ⟨ok,got⟩ := yes eq
      exact ⟨w,ready_iff.mpr ⟨ok,rfl⟩,(prior_iff ok).mpr got⟩
  · rw [ite_eq_right eq,ensure_iff]
    exact ⟨fun ⟨first,step⟩ => ⟨fun bad => False.elim (eq bad),fun _ => ⟨step.symm,first⟩⟩,
      fun ⟨_,yes⟩ => ⟨(yes eq).2,(yes eq).1.symm⟩⟩

def entry (r : Realm) (p : TemporalFuture.Program) (i : ObjectId)
    (a : Trial) (args : List V) : Code S Unit :=
  seq (member p i args) (before r p i a.first)

theorem entry_iff : Runs sys (entry r p i trial args) w () t ↔ Entry r p i trial args w t := by
  rw [entry,seq_iff]
  constructor
  · rintro ⟨_,m,tail⟩
    obtain ⟨ok,rfl⟩ := member_iff.mp m
    exact ⟨ok,before_iff.mp tail⟩
  · rintro ⟨ok,rest⟩
    exact ⟨w,member_iff.mpr ⟨ok,rfl⟩,before_iff.mpr rest⟩

theorem entry_growth (h : Entry r p i trial args w t) :
    Growth w t (if trial.first then 0 else 1) 0 := by
  by_cases eq : p.op = .compare
  · have earlier := (h.2.1 eq).2
    cases trial with
    | mk arg first =>
      cases earlier with
      | first => exact unchanged _
      | second _ hit _ => exact (creation hit).2
  · obtain ⟨rfl,yes⟩ := h.2.2 eq
    rw [ite_eq_left yes]
    exact unchanged _

end JsProof.Test262.TemporalFutureComposition
