import FlowGlobalIdentityCell

/-!
The backup cell and the mutable intrinsic have different flags.
Read the backup from the intermediate heap in the finally clause.
Both names remain bound to the original value after restoration.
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

def restore (call : Calls S) (strict : Bool) (i : ObjectId) (k q : Key) (rhs : V) : Action S :=
  (read call i k 1).bind fun previous =>
    (assign call strict i q previous).bind fun
    | .normal _ => cleanup (assign call strict i k rhs)
        ((read call i q 1).bind fun saved => assign call strict i k saved)
    | failure => .done failure

theorem restoration (source : Own w i k old true false true)
    (saved : Restored w i k q old rhs u) (call : Calls S) (strict : Bool) :
    Trace (restore call strict i k q rhs) w (.normal rhs) u := by
  obtain ⟨_,_,backup,changed,copied,_,last⟩ := saved.trace
  refine bind_iff.mpr ⟨_,_,read_iff.mpr (source.load call),bind_iff.mpr
    ⟨_,_,trace_iff.mpr (assigned backup call strict),cleanup_iff.mpr ?_⟩⟩
  exact ⟨_,_,_,trace_iff.mpr (assigned changed call strict),bind_iff.mpr
    ⟨_,_,read_iff.mpr (copied.load call),trace_iff.mpr (assigned last call strict)⟩,saved.completion⟩

theorem restore_iff {handlers : Calls S} (source : Own w i k old true false true)
    (declared : Own w i q .undef true true false) (ne : k ≠ q) :
    Trace (restore handlers strict i k q rhs) w out u ↔
      out = .normal rhs ∧ Restored w i k q old rhs u := by
  constructor
  · intro ran
    obtain ⟨t,ready⟩ := GlobalIdentity.restore source declared ne rhs
    obtain ⟨rfl,rfl⟩ := AnnexEvalComposition.unique ran (restoration source ready handlers strict)
    exact ⟨rfl,ready⟩
  · rintro ⟨rfl,ready⟩
    exact restoration source ready handlers strict

def save (call : Hook) (strict : Bool) (which : Intrinsic) (rhs : V) : Action (Option Text) :=
  restore call strict 0 (varKey which.name) (varKey which.copy) rhs

theorem save_iff {which id} :
    Trace (save call strict which rhs) (setup which id) out t ↔
      out = .normal rhs ∧
        Restored (setup which id) 0 (varKey which.name) (varKey which.copy) (.object id) rhs t := by
  obtain ⟨_,source,declared,ne⟩ := GlobalIdentity.editable which id
  exact restore_iff source declared ne

def readonly (call : Hook) (strict : Bool) (x : GlobalPrimitive.Name) (v : V) :
    Code Store V :=
  (GlobalPrimitiveComposition.assign call x 0 strict v).bind fun signal =>
    require (signal = .typeError) <|
      (read call 0 x.key 1).bind fun check =>
        require (check = .primitive x.value) (.done .undef)

theorem readonly_iff {x : GlobalPrimitive.Name} :
    Trace (readonly call strict x v) (GlobalPrimitive.root x) old t ↔
      old = .undef ∧ strict = true ∧ t = GlobalPrimitive.root x := by
  have fixed := GlobalPrimitive.root_fixed x
  rw [Trace,trace_iff,readonly,sequence,GlobalPrimitiveComposition.rejected fixed]
  dsimp only [Bind.bind,Option.bind]
  cases strict with
  | false =>
    rw [ite_eq_right (by decide),require,ite_eq_right (by intro q;cases q)]
    exact ⟨(fun a => nomatch a),fun a => nomatch a.2.1⟩
  | true =>
    rw [ite_eq_left rfl,require,ite_eq_left rfl,sequence,GlobalPrimitiveComposition.load fixed]
    dsimp only [Bind.bind,Option.bind]
    rw [require,ite_eq_left rfl,effect,Option.some.injEq,Prod.mk.injEq]
    exact ⟨fun a => ⟨a.1.symm,rfl,a.2.symm⟩,fun a => ⟨a.1.symm,a.2.2.symm⟩⟩

end JsProof.Test262.GlobalIdentityComposition
