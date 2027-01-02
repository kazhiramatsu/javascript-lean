import FlowClassicForDeepBindings
import FlowClassicForSimulation
import FlowLinearIsolate
import Test262ClassicForEmptyScope

/-!
An eval-local binding takes precedence over an outer property.
A direct or sloppy global write preserves the configurable flag
of an existing property. The lookup can block on an absent name.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForEmptyComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicForComposition (Actions Models Execution execution_iff Simulation)
open ClassicForEmpty (Site Store Rules selected last projection location caller)
open ForOf (Exit Scalar Fault)
variable {site : Site} {s t : Store} {v : Scalar} {strict : Bool}
  {p : ClassicForEmpty.Program} {kind : ClassicForEmpty.Context}


def load : Code Store Scalar :=
  .read fun s => match s.lexical with
    | some v => .done v
    | none => match s.global with
      | .own _ v => .done v
      | .missing => .blocked "missing counter"

theorem load_eq (s : Store) : effect load s = s.read.map fun v => (v,s) := by
  obtain ⟨global,lexical⟩ := s
  cases lexical <;> cases global <;> rfl

theorem load_iff : Trace load s v s ↔ s.read = some v := by
  rw [Trace,trace_iff,load_eq]
  cases s.read with
  | none => exact ⟨(fun h => nomatch h),fun h => nomatch h⟩
  | some =>
    dsimp only [Option.map]
    rw [Option.some.injEq,Prod.mk.injEq,and_iff_left rfl,Option.some.injEq]

def put (strict : Bool) (v : Scalar) : Code Store Unit :=
  .read fun s => match s.lexical with
    | some _ => .write {s with lexical := some v} (.done ())
    | none =>
      (isolate s.global (ClassicForDeepComposition.put strict v)).bind fun updated =>
        .write ⟨updated.2,none⟩ (.done ())

theorem put_eq (strict v s) : store (put strict v) s = s.put strict v := by
  obtain ⟨global,lexical⟩ := s
  cases lexical with
  | some => rfl
  | none =>
    rw [put,store_read,Store.put]
    dsimp only
    rw [store_bind,isolate_eq,store_effect,ClassicForDeepComposition.put_eq]
    cases global.put strict v <;> rfl

theorem put_iff : Trace (put strict v) s () t ↔ s.put strict v = some t := by
  rw [Trace,store_trace,put_eq]

theorem holding_injective (site : Site) (u v : Nat)
    (same : site.holding (.num u) = site.holding (.num v)) : u = v := by
  have h := congrArg Store.read same
  rw [(ClassicForEmpty.resolve site false _ .undef).1,
    (ClassicForEmpty.resolve site false _ .undef).1] at h
  cases h; rfl

def CounterView (kind : ClassicForEmpty.Context) (strict : Bool) (p : ClassicForEmpty.Program) :=
  let proj := projection kind strict p
  Trace (put strict (.num 0)) ((location kind strict p).holding .undef) () (proj 0) ∧
  (∀ k, k < p.limit →
    Trace load (proj k) (.num k) (proj k) ∧
    Trace (put strict (.num (k+1))) (proj k) () (proj (k+1)) ∧
    ClassicForUpdate.Exact k ∧ ClassicForUpdate.Exact (k+1)) ∧
  Trace load (proj p.limit) (.num p.limit) (proj p.limit) ∧
  (proj p.limit).global = caller kind strict p.declares (.num p.limit)

theorem view_iff : CounterView kind strict p ↔ ClassicForEmpty.CounterView kind strict p :=
  and_congr put_iff (and_congr
    (forall_congr' fun _ => imp_congr Iff.rfl (and_congr load_iff (and_congr put_iff Iff.rfl)))
    (and_congr load_iff Iff.rfl))

end JsProof.Test262.ClassicForEmptyComposition
