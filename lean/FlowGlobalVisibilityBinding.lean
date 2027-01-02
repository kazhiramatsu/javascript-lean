import FlowFunctionNewCreate
import Test262GlobalVisibility

/-!
Only declared writable slots are in the global loop model.
Validate that shape before ordinary Set. Strict direct eval writes
a private cell. Loading either binding reads the post-state and
works for every possible getter implementation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GlobalVisibilityComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object Key ObjectId Calls)
open Values (Text)
open GeneratorMeta (V)
open Constants (Addresses Site)
open GlobalVisibility (Store Binding Related Hidden Loop Known Installed Readable Checks
  Setup ObjectAt varKey identify ascii)
open FunctionNewComposition (read read_iff put put_iff)
abbrev Script := GlobalVisibility.Program
abbrev Hook := Calls (Option Text)
variable {p : Script} {strict dynamic : Bool} {call : Hook} {h t : Store} {b : Binding}
  {i fn : ObjectId} {ids : Addresses} {tests ks : List Text} {k : Text}

def eligible (b : Binding) (i : ObjectId) (h : Store) : Bool :=
  match b with
  | .declarative => true
  | .property x conf =>
    match h.node i with
    | none => false
    | some o => match o.own (.string x) with
      | some (.data _ true true c) => decide (c = conf)
      | _ => false

theorem eligible_iff : eligible b i h = true ↔ b.Bound i h := by
  cases b with
  | declarative => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | property x conf =>
    rw [eligible,Binding.Bound]
    constructor
    · cases node : h.node i with
      | none => intro bad;cases bad
      | some o =>
        dsimp only
        split
        · rename_i v c own
          intro ok
          cases of_decide_eq_true ok
          exact ⟨_,_,rfl,own⟩
        · intro bad; cases bad
    · rintro ⟨o,v,node,own⟩
      rw [node]
      dsimp only
      rw [own]
      exact decide_eq_true rfl

theorem declared (hit : b.assign i k h = some t) : b.Bound i h := by
  cases b with
  | declarative => trivial
  | property x conf =>
    rw [Binding.assign] at hit
    obtain ⟨o,node,hit⟩ := GeneratorMeta.unpack hit
    obtain ⟨d,own,hit⟩ := GeneratorMeta.unpack hit
    rcases d with ⟨v,w,e,c⟩|_
    · cases w <;> cases e <;> try cases hit; done
      dsimp only at hit
      split at hit
      · rename_i eq;cases eq;exact ⟨_,_,node,own⟩
      · cases hit
    · cases hit

def assign (call : Hook) (b : Binding) (i : ObjectId) (k : Text) : Code Store Unit :=
  .read fun h => insist (eligible b i h) <|
    match b with
    | .declarative => .write {h with extra := some k} (.done ())
    | .property x _ => put call i (.string x) (.primitive (.text k)) 1

def load (call : Hook) (b : Binding) (i : ObjectId) : Code Store V :=
  match b with
  | .declarative => .read fun h => fetch h.extra fun k => .done (.primitive (.text k))
  | .property x _ => read call i (.string x) 1

theorem updated (hit : b.assign i k h = some t) :
    Related h t ∧ b.Bound i t ∧ b.Updated i h k t := by
  obtain ⟨u,step,rest⟩ := Binding.update k (declared hit)
  cases Option.some.inj (hit.symm.trans step)
  exact rest

theorem store_and_read (call : Hook) (hit : b.assign i k h = some t) :
    Trace (assign call b i k) h () t ∧ Trace (load call b i) t (.primitive (.text k)) t := by
  have written := (updated hit).2.2
  have ready := eligible_iff.mpr (declared hit)
  rw [assign,Trace,Flow.VM.execution_iff,Flow.Runs.read_iff,insist,ite_eq_left ready]
  cases b with
  | declarative =>
    cases hit; exact ⟨.write .done,trace_iff.mpr rfl⟩
  | property x conf =>
    exact ⟨Flow.VM.execution_iff.mp (put_iff.mpr (written call).1),read_iff.mpr (written call).2⟩

theorem assign_eq (call b i k h) : store (assign call b i k) h = b.assign i k h := by
  cases ready : eligible b i h with
  | true =>
    obtain ⟨t,hit,_⟩ := Binding.update k (eligible_iff.mp ready)
    exact (store_trace.mp (store_and_read call hit).1).trans hit.symm
  | false =>
    rw [assign,store_read,insist,ite_eq_right (by rw [ready];decide)]
    cases hit : Binding.assign b i k h with
    | none => rfl
    | some t => cases ready.symm.trans (eligible_iff.mpr (declared hit))

end JsProof.Test262.GlobalVisibilityComposition
