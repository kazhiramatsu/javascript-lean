import FlowGlobalIdentityNames

/-!
Allocate the fresh object only after all standard comparisons
have completed. Store its address through ordinary Set before
comparing the identifier and property views of the new object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GlobalIdentityComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Heap Object Key ObjectId Calls)
open Values (Text)
open Constants (Identity Addresses)
open GlobalVisibility (Store ObjectAt varKey ascii)
open GlobalVisibilityComposition (Hook define define_eq)
open GlobalIdentity (V Own Wrote Restored setup Intrinsic Form Same Visible standardIds variableKey)
open GlobalPrimitive (num)
open FunctionNewComposition (read read_iff put put_iff)
variable {S : Type} {w u : Heap S} {k q : Key} {v old : V} {i : ObjectId} {rhs : V}
  {strict onlyStrict : Bool} {call : Hook} {h t : Store} {p : Script}
  {out : Objects.Completion V} {keys : List Text} {slot : Identity → ObjectId}

open EvalBaseComposition (fresh fresh_eq)

def objectLiteral (call : Hook) : Code Store Unit :=
  (fresh {}).bind fun id =>
    (put call 0 (.string variableKey) (.object id) 1).bind fun _ => compare call variableKey

theorem literal_ok {ids} (ok : Visible strict ids keys t) (call : Hook) :
    store (objectLiteral call) (GlobalIdentity.start ids keys) = some t := by
  have freshOne : effect (fresh {}) (GlobalIdentity.start ids keys) =
      some (1,((GlobalIdentity.start ids keys).allocate {}).2) := rfl
  rw [objectLiteral,store_continue freshOne,
    store_prefix (store_trace.mp (put_iff.mpr (ok.write.write call))),compare_ok ok.variableRead]

def visible (call : Hook) (strict : Bool) (ids : Addresses) (keys : List Text) : Code Store V :=
  (prepare ids keys).bind fun _ =>
    (self call strict).bind fun _ =>
      (probes call keys).bind fun _ =>
        (objectLiteral call).bind fun _ => .done .undef

theorem observed {ids} (ok : Visible strict ids keys t) (call h) :
    Trace (visible call strict ids keys) h .undef t := by
  refine then_iff.mpr ⟨_,store_trace.mpr (prepared ..),then_iff.mpr
    ⟨_,store_trace.mpr (self_ok ok.self.2 call strict),then_iff.mpr
      ⟨_,store_trace.mpr (probes_ok call ok.standard),then_iff.mpr
        ⟨_,store_trace.mpr (literal_ok ok call),done_iff.mpr ⟨rfl,rfl⟩⟩⟩⟩⟩

theorem visible_iff :
    Trace (visible call strict (standardIds slot) keys) h v t ↔
      v = .undef ∧ Visible strict (standardIds slot) keys t := by
  constructor
  · intro ran
    obtain ⟨_,_,afterSetup⟩ := then_iff.mp ran
    obtain ⟨_,_,afterSelf⟩ := then_iff.mp afterSetup
    obtain ⟨_,checked,_⟩ := then_iff.mp afterSelf
    obtain ⟨_,ok⟩ := GlobalIdentity.visible slot strict (probes_known checked)
    obtain ⟨rfl,rfl⟩ := AnnexEvalComposition.unique ran (observed ok call h)
    exact ⟨rfl,ok⟩
  · rintro ⟨rfl,ok⟩;exact observed ok call h

end JsProof.Test262.GlobalIdentityComposition
