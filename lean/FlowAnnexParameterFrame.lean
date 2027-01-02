import FlowAnnexBarrierLayer
import FlowLinearSnapshot
import FlowLinearIsolate
import Test262AnnexParameterFrame

/-!
An ordinary formal belongs to the caller's mutable variable frame.
A parameter with an initializer has a separate outer parameter binding.
Search lexical, variable and parameter frames in that order. The
snapshot around the variable lookup is read-only. No getter or
abrupt completion is part of this restricted variable projection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexParameterComposition
open Objects Flow.Linear
open AnnexEval (State Home V Form Literal)
open AnnexParameter (Origin)
open GeneratorMeta (num key str ascii)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {o : Origin} {s t u z : State} {v : V} {strict : Bool} {name : String} {lit : Literal}


open AnnexEvalComposition (get get_eq declare_eq)

def slots : List String → Code Object Unit
  | [] => .done ()
  | name::xs =>
    (AnnexEvalComposition.declare (key name) false).bind fun _ => slots xs

theorem slots_eq (xs : List String) (g : Object) :
    store (slots xs) g = AnnexParameter.declare xs g := by
  induction xs generalizing g with
  | nil => rfl
  | cons x xs ih =>
    rw [slots,AnnexParameter.declare]
    exact store_after (declare_eq ..) ih

def entry : Origin → Option V
  | .formal none => some .undef
  | .formal (some n) => some (num n)
  | _ => none

theorem entry_eq (o : Origin) : entry o = o.localEntry := by
  cases o with
  | formal n => cases n <;> rfl
  | _ => rfl

def seed (o : Origin) : Code State Unit :=
  (isolate ({} : Object) (slots o.slots)).bind fun out =>
    .write {globals := out.2,locals := {main := entry o}} (.done ())

theorem seed_eq (o : Origin) :
    store (seed o) {} = AnnexParameter.seed o := by
  rw [seed,store_bind,isolate_eq,store_effect,slots_eq,entry_eq,AnnexParameter.seed]
  cases AnnexParameter.declare o.slots {} <;> rfl

def parameter : Origin → Option V
  | .optional n none => some (num n)
  | .optional _ (some actual) => some (num actual)
  | _ => none

theorem parameter_eq (o : Origin) : parameter o = o.outerParam := by
  cases o with
  | optional _ actual => cases actual <;> rfl
  | _ => rfl

def load (o : Origin) : Code State V :=
  match o.lexical with
  | some v => .done v
  | none => .read fun s =>
    (snapshot s (get o.home .f)).bind fun
      | some (v,_) => .done v
      | none => fetch (parameter o) .done

theorem load_eq (o : Origin) (s : State) :
    effect (load o) s = (AnnexParameter.load o s).map fun v => (v,s) := by
  rw [load,AnnexParameter.load]
  cases o.lexical with
  | some => rfl
  | none =>
    dsimp only
    rw [effect,sequence,snapshot_eq,get_eq,parameter_eq]
    cases AnnexEval.get s o.home .f with
    | some => rfl
    | none => cases o.outerParam <;> rfl

theorem load_iff :
    Trace (load o) s v t ↔ AnnexParameter.load o s = some v ∧ s = t := by
  rw [Trace,trace_iff,load_eq]
  cases AnnexParameter.load o s with
  | none => exact ⟨(fun h => nomatch h),fun h => nomatch h.1⟩
  | some x =>
    dsimp only [Option.map]
    rw [Option.some.injEq,Prod.mk.injEq,Option.some.injEq]

end JsProof.Test262.AnnexParameterComposition
