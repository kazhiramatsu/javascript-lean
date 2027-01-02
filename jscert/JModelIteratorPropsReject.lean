import JModelIteratorPropsAccessor

/-!
A direct setter call can reject a primitive receiver or its home object. Ordinary assignment reaches the same setter through the descriptor chain. The ordered test sequence only continues on the expected TypeError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorClients
open Test262 Objects
open GeneratorMeta (V key flag Probe ascii)
open IteratorTrace (Cell Memory Response data root arrayProto)
open IteratorPlan (iterProto iterCtor staticRead)
open IteratorProps (Site realm)
open IteratorReceipt (result result_iff)
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect store store_effect store_iff store_bind store_then
  store_read store_write store_fetch store_test update_eq insist fetch emit emit_effect)

open IteratorProps (Observation Trial Write)
open IteratorProps.Accessor (call expected)
open Flow.Linear (sequence continue_eq store_then)

def attempt (s : Site) : Trial → Code Memory (Objects.Completion V)
  | .callPrimitive d txt => emit (call s s.setter (.primitive d) [.primitive (.text txt)])
  | .callHome txt => emit (call s s.setter (.object iterProto) [.primitive (.text txt)])
  | .assignHome txt =>
    (IteratorProperty.assign (call s) iterProto s.key (.primitive (.text txt))).bind fun r =>
      .read fun t => .done (Outcome.map (fun _ => Objects.Value.undef) (r,t)).1

theorem attempt_eq (s : Site) (x : Trial) (h : Memory) :
    effect (attempt s x) h = IteratorProps.Accessor.attempt s h x := by
  cases x with
  | assignHome txt =>
    rw [attempt,sequence,IteratorProperty.assign_eq,IteratorProps.Accessor.attempt]
    cases Objects.set (call s) h iterProto s.key (.primitive (.text txt)) (.object iterProto)
        h.nodes.length <;> rfl
  | _ => rfl

def trials (s : Site) : List Trial → Code Memory Unit
  | [] => .done ()
  | x :: xs => (attempt s x).bind fun
    | .typeError => .read fun t => insist (!(data t).invalid) (trials s xs)
    | _ => .blocked "expected a setter TypeError"

theorem trials_eq (s : Site) (xs : List Trial) (h : Memory) :
    store (trials s xs) h = IteratorProps.Accessor.test s h xs := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih =>
    rw [trials,store_bind,attempt_eq,IteratorProps.Accessor.test]
    apply continue_eq
    rintro ⟨r,t⟩
    cases r with
    | typeError => rw [store_read,store_test,ih]
    | _ => rfl

theorem rejected_iff {s : Site} {xs : List Trial} {h t : Memory} :
    Ends (trials s xs) h () t ↔ IteratorProps.Accessor.Rejected s h xs t := by
  rw [relation,store_iff,trials_eq]
  constructor
  · exact IteratorProps.Accessor.rejected
  · intro ok
    induction ok with
    | done => rfl
    | next hit valid _ ih =>
      rw [IteratorProps.Accessor.test,hit]
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [valid]
      exact ih

theorem trial_cut {s : Site} {xs ys : List Trial} {h t : Memory} :
    Ends (trials s (xs ++ ys)) h () t ↔
      ∃ m, Ends (trials s xs) h () m ∧ Ends (trials s ys) m () t := by
  induction xs generalizing h with
  | nil =>
    rw [List.nil_append]
    constructor
    · intro tail; exact ⟨h,relation.mpr .done,tail⟩
    · rintro ⟨_,first,tail⟩; cases relation.mp first; exact tail
  | cons x rest ih =>
    rw [List.cons_append,rejected_iff]
    constructor
    · intro ok
      cases ok with
      | next hit valid tail =>
        obtain ⟨m,first,last⟩ := ih.mp (rejected_iff.mpr tail)
        exact ⟨m,rejected_iff.mpr (.next hit valid (rejected_iff.mp first)),last⟩
    · rintro ⟨m,first,last⟩
      cases rejected_iff.mp first with
      | next hit valid tail =>
        exact .next hit valid (rejected_iff.mp (ih.mpr ⟨_,rejected_iff.mpr tail,last⟩))

end JsProof.JSCert.Registered.IteratorClients
