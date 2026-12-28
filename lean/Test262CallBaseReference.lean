import ObjectCallSequence
import Test262WithEvalReference

/-!
ECMA-262 (2025) §13.3.6.2 and §9.1.1.2.10. An identifier call obtains a receiver through the owner returned by environment resolution. Only an object record with the with-environment flag set supplies a binding object. Shadowed or masked records are skipped before the target and argument list are evaluated.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallBase
open Values (Text)
open GeneratorMeta (V key ascii unpack repack)
open Objects (ObjectId Heap Object Descriptor Outcome)
open Objects.Compound
open Objects.CallSequence (Target Action Argument Collected dispatch)
open WithEval (claim fetch assign context environment globalScope)

def withBase : Env.Record → V
  | .object i true => .object i
  | _ => .undef

theorem withBase_iff {r : Env.Record} {i : ObjectId} :
    withBase r = .object i ↔ r = .object i true := by
  constructor
  · intro got
    cases r with
    | frame => cases got
    | object id flag => cases flag <;> cases got; rfl
  · rintro rfl
    rfl

variable {S : Type} {h t u : Heap S} {c : Env.Context S} {scope : List Env.Record}
  {owner : Env.Record} {fn : V} {id : ObjectId}

def target (c : Env.Context S) (scope : List Env.Record) : Action S Target := fun h =>
  chain (Env.resolve c h scope) fun r a =>
    chain (Env.read c a r) fun pair t =>
      some (.normal ⟨pair.2,withBase pair.1⟩,t)

theorem targetOf (resolved : Env.Resolves c h scope (.normal (some owner),u))
    (read : Env.read c u (some owner) = some (.normal (owner,fn),t)) :
    target c scope h = some (.normal ⟨fn,withBase owner⟩,t) := by
  rw [target,Env.resolve_iff.mpr resolved]
  change chain (Env.read c u (some owner)) _ = _
  rw [read]
  rfl

theorem located (looked : fetch c scope owner h = some (fn,t)) :
    target c scope h = some (.normal ⟨fn,withBase owner⟩,t) := by
  obtain ⟨_,resolved,read⟩ := WithEval.fetch_iff.mp looked
  exact targetOf resolved read

theorem supplied {ops : Objects.Invocation.Operations S} {args values out}
    (looked : fetch c scope owner h = some (.object id,t))
    (argsDone : Collected t [] args (.normal values,u))
    (valid : ops.callable u id = true)
    (applied : ops.call u id (withBase owner) values = some out) :
    dispatch ops h (target c scope) args = some out :=
  Objects.CallSequence.receiver (located looked) argsDone valid applied

theorem masked {r : Env.Record}
    (no : Env.has c h r = some (.normal false,t)) :
    target c (r::scope) h = target c scope t := by
  have passed : Env.resolve c h (r::scope) = Env.resolve c t scope := by
    rw [Env.resolve,no]
    rfl
  rw [target,target,passed]

end JsProof.Test262.CallBase
