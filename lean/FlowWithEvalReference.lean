import FlowTryWithAccess
import FlowReturnFlowCall
import FlowLinearOptional
import Test262WithEvalReference

/-!
A reference first walks the lexical environment. Object records use
HasProperty and the unscopables checks, while frame records consult
the caller's local slots. The selected owner is retained through later
effects. Lookup failures and abrupt completions have separate routes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.WithEvalComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap Completion)
open Objects.Compound
open WithEnvironment (Action)
open GeneratorMeta (V key num str flag)
open WithEval (globalScope environment)
variable {S A B : Type} {h t u : Heap S} {c : Env.Context S} {rs : List Env.Record}
  {r : Env.Record} {v : V}

def present (c : Env.Context S) : Env.Record → Action S Bool
  | .object i w => WithEnvironment.has c i w
  | .frame i => .read fun h => .done (.normal (c.load h i).isSome)

theorem present_eq (c : Env.Context S) (r h) : effect (present c r) h = Env.has c h r := by
  cases r with
  | object => exact WithEnvironment.has_eq ..
  | frame => rfl

def resolve (c : Env.Context S) : List Env.Record → Action S (Option Env.Record)
  | [] => .done (.normal none)
  | r::rest => Flow.ObjectEffect.next (present c r) fun hit =>
      if hit then .done (.normal (some r)) else resolve c rest

theorem resolve_eq (c : Env.Context S) (rs h) : effect (resolve c rs) h = Env.resolve c h rs := by
  induction rs generalizing h with
  | nil => rfl
  | cons r rs ih =>
    rw [resolve,Flow.ObjectEffect.next,sequence,present_eq,Env.resolve]
    cases Env.has c h r with
    | none => rfl
    | some pair =>
      obtain ⟨out,t⟩ := pair
      cases out with
      | normal found => cases found with
        | true => rfl
        | false => exact ih _
      | _ => rfl

def claim (c : Env.Context S) (rs : List Env.Record) (r : Env.Record) :
    Code (Heap S) Unit :=
  (resolve c rs).bind fun
    | .normal (some a) => require (a = r) (.done ())
    | _ => .blocked "unresolved reference"

theorem claim_eq (c : Env.Context S) (rs r h) :
    store (claim c rs r) h = WithEval.claim c rs r h := by
  rw [claim,store_bind,resolve_eq,WithEval.claim]
  apply continue_eq
  rintro ⟨out,t⟩
  cases out with
  | normal candidate =>
    cases candidate with
    | some a => exact store_require ..
    | none => rfl
  | _ => rfl

theorem claim_iff : Trace (claim c rs r) h () t ↔ Env.Resolves c h rs (.normal (some r),t) := by
  rw [Trace,store_trace,claim_eq,WithEval.claim_iff]

def access (c : Env.Context S) : Option Env.Record → Action S (Env.Record × V)
  | none => WithEnvironment.missing c
  | some (.object i w) => WithEnvironment.load c i w
  | some (.frame i) => .read fun h =>
      fetch (c.load h i) fun x => .done (.normal (.frame i,x))

theorem access_eq (c : Env.Context S) (r h) : effect (access c r) h = Env.read c h r := by
  rcases r with _|⟨i,w⟩|i
  · rfl
  · exact WithEnvironment.load_eq ..
  · rw [access,effect,Env.read];cases c.load h i <;> rfl

def load (c : Env.Context S) (rs : List Env.Record) (r : Env.Record) : Code (Heap S) V :=
  (claim c rs r).bind fun _ =>
    (access c (some r)).bind fun
    | .normal (_,x) => .done x
    | _ => .blocked "failed GetValue"

theorem load_eq (c : Env.Context S) (rs r h) :
    effect (load c rs r) h = WithEval.fetch c rs r h := by
  rw [load,resume,claim_eq,WithEval.fetch]
  apply continue_eq;intro t
  rw [sequence,access_eq]
  apply continue_eq;rintro ⟨out,u⟩
  cases out <;> rfl

theorem load_iff :
    Trace (load c rs r) h v t ↔ ∃ u, Trace (claim c rs r) h () u ∧
      Trace (access c (some r)) u (.normal (r,v)) t := by
  rw [Trace,trace_iff,load_eq,WithEval.fetch_iff]
  apply exists_congr;intro u
  rw [claim_iff,Trace,trace_iff,access_eq]

end JsProof.Test262.WithEvalComposition
