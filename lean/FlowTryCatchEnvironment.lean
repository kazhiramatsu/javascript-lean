import FlowAnnexConflictError
import FlowLinearIsolate
import FlowTryFlowCall
import Test262TryCatchDeclaration

/-!
Resolve each name against the inner, lexical and global records in
that order. GetValue on a missing binding may throw. Assignment
requires an actual reference and observes the store after resolution.
Only the value-only probes discard the projected read state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryCatchComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open TryCatch (World V context scopes)
open TryFlowComposition (Implements)
variable {s t : World} {strict : Bool} {name : String} {v : V} {out : TryFlow.Result V}

open AnnexConflictComposition (resolve resolution)
open Objects.Compound
abbrev Statement := TryFlowComposition.Block World V
abbrev Handler := TryFlowComposition.Catch World V

def read (strict : Bool) (name : String) : Statement :=
  let c := context strict name
  (resolve c scopes).bind fun
    | .normal ptr =>
      (Flow.ObjectEffect.lift (fun s => Env.read c s ptr)).bind fun
        | .normal (_,v) => .done (.normal (some v))
        | .throwValue err => .done (.thrown err)
        | .typeError => .blocked "unsupported read failure"
    | _ => .blocked "unsupported resolution failure"

theorem read_eq (strict name s) : effect (read strict name) s = TryCatch.read strict name s := by
  rw [read,sequence,implementation_eq (resolution _ _),TryCatch.read]
  apply continue_eq
  rintro ⟨ptr,u⟩
  cases ptr with
  | normal binding =>
    dsimp only
    rw [sequence,implementation_eq (Flow.ObjectEffect.atomic _)]
    apply continue_eq
    rintro ⟨status,w⟩
    cases status <;> rfl
  | _ => rfl

def value (strict : Bool) (name : String) : Code World V :=
  .read fun s => (isolate s (read strict name)).bind fun
    | (.normal (some v),_) => .done v
    | _ => .blocked "missing binding value"

theorem value_eq (strict name s) : effect (value strict name) s =
    (TryCatch.fetch strict name s).map fun x => (x,s) := by
  rw [value,effect,sequence,isolate_eq,read_eq,TryCatch.fetch]
  cases TryCatch.read strict name s with
  | none => rfl
  | some pair =>
    obtain ⟨result,t⟩ := pair
    cases result with
    | normal slot => cases slot <;> rfl
    | _ => rfl

theorem value_iff : Trace (value strict name) s v s ↔ TryCatch.fetch strict name s = some v := by
  rw [Trace,trace_iff,value_eq]
  cases TryCatch.fetch strict name s with
  | none => constructor <;> intro eq <;> cases eq
  | some => rw [Option.map_some,Option.some.injEq,Option.some.injEq,Prod.mk.injEq,and_iff_left rfl]

def write (strict : Bool) (name : String) (v : V) : Code World Unit :=
  let c := context strict name
  (resolve c scopes).bind fun
    | .normal (some ptr) =>
      (Flow.ObjectEffect.lift (fun s => Env.write c s ptr v)).bind fun
        | .normal _ => .done ()
        | _ => .blocked "failed binding write"
    | _ => .blocked "no assignment target"

theorem write_eq (strict name v s) :
    store (write strict name v) s = TryCatch.write strict name v s := by
  rw [write,store_bind,implementation_eq (resolution _ _),TryCatch.write]
  apply continue_eq
  rintro ⟨ptr,u⟩
  cases ptr with
  | normal binding =>
    cases binding with
    | none => rfl
    | some addr =>
      dsimp only
      rw [store_bind,implementation_eq (Flow.ObjectEffect.atomic _)]
      apply continue_eq
      rintro ⟨status,w⟩
      cases status <;> rfl
  | _ => rfl

theorem write_iff : Trace (write strict name v) s () t ↔ TryCatch.write strict name v s = some t := by
  rw [Trace,store_trace,write_eq]

def assign (strict : Bool) (name : String) (v : V) : Statement :=
  (write strict name v).bind fun _ => .done (.normal (some v))

theorem assign_eq (strict name v s) :
    effect (assign strict name v) s = TryCatch.assign strict name v s := by
  rw [assign,resume,write_eq,TryCatch.assign];rfl

def property (v : V) (name : String) : Code World V :=
  match v with
  | .object i => AnnexConflictComposition.property i name
  | _ => .blocked "object required"

theorem property_eq (v name s) : effect (property v name) s =
    (TryCatch.property s v name).map fun x => (x,s) := by
  cases v with
  | object i => exact AnnexConflictComposition.property_eq s i name
  | _ => rfl

end JsProof.Test262.TryCatchComposition
