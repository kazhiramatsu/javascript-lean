import JSourceFormalUnique

/-! Encode every list of shared JavaScript values and follow either rule for selecting the first argument. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open JsProof.Flow

open Concrete Typed
open Typed.Total Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open ForLoop.Reference (labels)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Concrete.Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {v : Flow.Val} {n : Nat}

open Typed.Total.Heap Local
open Script.Global (Expression quiet quiet_normal)
variable {post : E .t_state} {e : Expression} {out : E .t_out}
  {l d k x y a : T} {strict : Bool} {args : E (.seq .t_value)}
  {env : E .t_env_loc} {key : E .t_string}

open Script.Global (six seven nil_eq bit_out false_bit)
variable {mid : E .t_state} {xs rest : T}

variable {bit : Bool} {name : T}

variable {vs : List Flow.Val} {s t : T}

def Formal.argv (vs : List Flow.Val) := ls (vs.map T.val)
def Formal.Values (s : T) (vs : List Flow.Val) : Prop :=
  ∀ v ∈ vs, Typed.Invariant.Value s (.val v)

theorem Formal.Values.later (vsOK : Formal.Values s vs) (growth : Later s t) :
    Formal.Values t vs := fun v h => (vsOK v h).later growth

theorem Formal.Values.input (vsOK : Formal.Values s vs) :
    Typed.Invariant.Value s (.val (GuardInput.actual vs)) := by
  cases vs with
  | nil => exact .primitive .undef
  | cons v tail => exact vsOK v (.head _)

theorem Formal.actual (vs : List Flow.Val) :
    Formal.first (Formal.argv vs) = .val (GuardInput.actual vs) := by
  cases vs <;> rfl

theorem Formal.Values.list (vsOK : Formal.Values s vs) :
    Has (.seq .t_value) (Formal.argv vs) ∧ (Formal.argv vs).ok = true := by
  induction vs with
  | nil => exact ⟨has_op (.group4 .nil_0) .nil (compute_eq r321 rfl rfl),Catch.nil_ok⟩
  | cons head tail ih =>
    have live := vsOK head (.head _)
    obtain ⟨ty,ok⟩ := ih (fun v member => vsOK v (.tail _ member))
    let a : E .t_value := ⟨_,live.typed⟩
    let rest : E (.seq .t_value) := ⟨_,ty⟩
    have list : (F.sym47 a rest).val = Formal.argv (head :: tail) :=
      compute_eq r47 (both_ok live.clean ok) rfl
    refine ⟨list ▸ (F.sym47 a rest).property,?_⟩
    simp [Formal.argv,ls,T.ok]

def Formal.Values.terms (vsOK : Formal.Values s vs) : E (.seq .t_value) :=
  ⟨_,vsOK.list.1⟩

theorem Formal.Values.supplies (vsOK : Formal.Values s vs) :
    ∃ arg tail, Formal.Supplies vsOK.terms arg tail ∧ arg.val = .val (GuardInput.actual vs) := by
  cases vs with
  | nil =>
    exact ⟨_,_,.inl ⟨Subtype.ext nil_eq.symm,rfl,rfl⟩,WithStmt.undef_value⟩
  | cons head rest =>
    have input := vsOK head (.head _)
    have tail : Formal.Values s rest := fun v h => vsOK v (.tail _ h)
    exact ⟨⟨_,input.typed⟩,tail.terms,.inr (Subtype.ext
      (compute_eq r47 (both_ok input.clean tail.list.2) rfl).symm),rfl⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Formal.Values.later
#print axioms JsProof.JSCert.Source.Formal.Values.input
#print axioms JsProof.JSCert.Source.Formal.actual
#print axioms JsProof.JSCert.Source.Formal.Values.list
#print axioms JsProof.JSCert.Source.Formal.Values.supplies
