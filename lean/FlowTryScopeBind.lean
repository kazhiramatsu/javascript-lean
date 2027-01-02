import FlowTryScopeEval

/-!
The supported dense arrays are exhausted exactly before the default.
Initialize any first binding before the default. The probe is captured
after the optional eval and before the catch block opens its own frame.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryScopeComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ParameterScope (Store Region Chain globals parameters variables)
open ParameterScopeComposition (put put_eq assign assign_eq save save_eq)
open Values (Datum Text)
open TryScope (Effect)
variable {s t : Store} {env : Chain} {a : Effect} {as bs : List Effect}
open TryScope (Pattern Payload asArray)
variable {pat : Pattern} {payload : Payload} {src : Text}

open ForOf.Lexical (atValue)

def takeFirst (first : Bool) (xs : List Datum) : Code Store Unit :=
  if first then
    match atValue (asArray xs) 0 with
    | .primitive x => update parameters (.initX x)
    | _ => .blocked "expected a primitive"
  else .done ()

theorem takeFirst_eq (first : Bool) (xs : List Datum) (s : Store) :
    store (takeFirst first xs) s =
      if first then do
        let .primitive x := atValue (asArray xs) 0 | none
        Effect.update parameters s (.initX x)
      else pure s := by
  cases first with
  | false => rfl
  | true =>
    simp only [takeFirst,ite_true]
    cases atValue (asArray xs) 0 <;> first | rfl | exact update_eq ..

def optional (first : Bool) : Option Text → Code Store Unit
  | none => .done ()
  | some code => require ((!first) = true) (evalWrite code)

theorem optional_eq (first : Bool) (code : Option Text) (s : Store) :
    store (optional first code) s =
      (match code with
      | none => some s
      | some text => do
        guard (!first)
        TryScope.evalWrite text s) := by
  cases code with
  | none => rfl
  | some text =>
    rw [optional,store_require,evalWrite_eq]

def defaults (first : Bool) (code : Option Text) (xs : List Datum) : Code Store Unit :=
  let n := if first then 1 else 0
  require (xs.length = n) <|
    (put .parameter "_" none).bind fun _ =>
    (takeFirst first xs).bind fun _ =>
    require (atValue (asArray xs) n = .undef) <|
      (optional first code).bind fun _ =>
      (save ⟨"probeParam","x"⟩ parameters).bind fun _ =>
      put .parameter "_" (some (.function ⟨parameters,"x"⟩))

def bind (pat : Pattern) (payload : Payload) : Code Store Unit :=
  match pat,payload with
  | .other,.scalar x => put .parameter "_" (some (.value x))
  | .simple,.scalar x => update parameters (.initX x)
  | .defaults first code,.items xs => defaults first code xs
  | _,_ => .blocked "catch pattern/payload mismatch"

def enter (pat : Pattern) (payload : Payload) : Code Store Unit :=
  (if pat.hasX then put .parameter "x" none else .done ()).bind fun _ => bind pat payload

theorem body_eq (pat : Pattern) (payload : Payload) (s : Store) :
    store (bind pat payload) (if pat.hasX then s.put .parameter "x" none else s) =
      TryScope.enter s pat payload := by
  cases pat <;> cases payload <;> first | rfl | exact update_eq .. | skip
  rename_i first code xs
  rw [TryScope.enter,bind,defaults]
  dsimp only
  rw [store_require]
  apply continue_eq
  intro _
  rw [store_prefix (put_eq ..)]
  rw [store_then,takeFirst_eq]
  cases first
  · apply continue_eq
    intro t
    rw [store_require]
    apply continue_eq
    intro _
    rw [store_then,optional_eq]
    cases code with
    | none =>
      dsimp only
      apply continue_eq
      intro u
      rw [store_then,save_eq]; rfl
    | some text =>
      change (TryScope.evalWrite text t >>= _) = (TryScope.evalWrite text t >>= _)
      apply continue_eq
      intro u
      rw [store_then,save_eq]; rfl
  · rw [ite_eq_left rfl,ite_eq_left rfl]
    cases atValue (asArray xs) 0 <;> first | rfl | skip
    apply continue_eq
    intro t
    rw [store_require]
    apply continue_eq
    intro _
    rw [store_then,optional_eq]
    cases code with
    | none =>
      dsimp only
      apply continue_eq
      intro u
      rw [store_then,save_eq]; rfl
    | some => rfl

theorem enter_eq (pat : Pattern) (payload : Payload) (s : Store) :
    store (enter pat payload) s = TryScope.enter s pat payload := by
  rw [enter,store_then,←body_eq]
  cases pat.hasX <;> rfl

end JsProof.Test262.TryScopeComposition
