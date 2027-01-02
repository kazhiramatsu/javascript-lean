import FlowTryCatchFrame

/-!
A declaration can write the global binding named foo without
mutating the caught object's field of the same name. Calling an empty
function requires fetching the installed function identity first.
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

open TryCatch (Seed Decl Initializer ReadBack)

def attempt (strict : Bool) : Seed → Statement
  | .error => .done (.thrown (.object 3))
  | _ => (value strict "o").bind fun obj => .done (.thrown obj)

theorem attempt_eq (strict seed s) : effect (attempt strict seed) s = Seed.attempt strict seed s := by
  cases seed with
  | error => rfl
  | data | method =>
    dsimp only [attempt,Seed.attempt]
    rw [sequence,value_eq]
    cases TryCatch.fetch strict "o" s <;> rfl

def declareVar (strict : Bool) : Initializer → Statement
  | .none => .done (.normal none)
  | .value v => (write strict "foo" (.primitive v)).bind fun _ => .done (.normal none)
  | .emptyFunction => (write strict "foo" (.object 10)).bind fun _ => .done (.normal none)

theorem declareVar_eq (strict rhs s) :
    effect (declareVar strict rhs) s = TryCatch.declareVar strict rhs s := by
  cases rhs with
  | none => rfl
  | value | emptyFunction => rw [declareVar,resume,write_eq,TryCatch.declareVar];rfl

def seen (strict : Bool) : ReadBack → Code World V
  | .binding => value strict "foo"
  | .member => (value strict "o").bind fun x => property x "foo"
  | .call => (value strict "foo").bind fun
    | .object 10 => fetch (TryFlow.discharge (V := V) .undef (.normal none)) fun
      | .ok result => .done result
      | .error _ => .blocked "empty function threw"
    | _ => .blocked "expected the installed empty function"

theorem seen_eq (strict mode s) : effect (seen strict mode) s =
    (TryCatch.seen strict s mode).map fun x => (x,s) := by
  cases mode with
  | binding => exact value_eq strict "foo" s
  | member =>
    rw [seen,sequence,value_eq,TryCatch.seen]
    cases TryCatch.fetch strict "o" s with
    | none => rfl
    | some x => exact property_eq x "foo" s
  | call =>
    rw [seen,sequence,value_eq,TryCatch.seen]
    cases TryCatch.fetch strict "foo" s with
    | none => rfl
    | some f =>
      cases f with
      | object i =>
        dsimp only [Option.map,Option.bind,Bind.bind]
        cases i <;> repeat' first | rfl | (rename_i n; cases n)
      | _ => rfl

def declaration (strict : Bool) (d : TryCatch.Decl) :=
  accept (attempt strict d.payload) (catchAs "e" (declareVar strict d.rhs))

def Declared (strict : Bool) (d : TryCatch.Decl) : Prop :=
  ∃ t, Trace (declaration strict d) d.payload.initial () t ∧
    Trace (seen strict d.test) t (.primitive d.expected) t

theorem declaration_iff {d : TryCatch.Decl} : Declared strict d ↔ d.Right strict := by
  apply exists_congr
  intro u
  rw [declaration,accept_iff (attempt_eq _ _) (catchAs_eq (declareVar_eq _ _) _),
    Trace,trace_iff,seen_eq]
  apply and_congr_right
  intro _
  cases TryCatch.seen strict u d.test with
  | none => constructor <;> intro h <;> cases h
  | some => rw [Option.map_some,Option.some.injEq,Option.some.injEq,Prod.mk.injEq,and_iff_left rfl]

theorem non_alias (strict : Bool) (old new : Values.Datum) :
    Declared strict ⟨.data old,.value new,.member,old⟩ :=
  declaration_iff.mpr (TryCatch.non_alias strict old new)

end JsProof.Test262.TryCatchComposition
