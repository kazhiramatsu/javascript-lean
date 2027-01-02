import JModelJSONCommands
import Test262JSONBigInt

/-!
BigInt hooks are fresh methods installed by ordinary Set or by an
accessor descriptor. Before root serialization, reserve the getter's
fresh arrow identity and the optional replacer in that order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONBigHook
open Test262 JSONBigInt Objects
open BigIntMethod (Origin)
open GeneratorMeta (V)
open Flow.Linear (Code effect)
open AsyncMachine (Ends)

def allocate (body : Hook) : Code JSONBigInt.State ObjectId :=
  .action (fun h => some (method h body)) "BigInt hook"

def getter (origin : Origin) (fn : ObjectId) : JSONEffect.Op Info Objects.Value :=
  JSONEffect.lift fun h =>
    Properties.applyOne .object h (proto origin) hookKey (accessor fn)

def write (origin : Origin) (fn : ObjectId) : JSONEffect.Op Info Bool :=
  JSONEffect.lift fun h =>
    Objects.set JSONReviver.noGetters h (proto origin) hookKey (.object fn)
      (.object (proto origin)) h.nodes.length

inductive Setup (s : JSONBigInt.State) (origin : Origin) (body : Hook) : JSONBigInt.State → Prop where
  | getter : body = .strictGetter → Ends (allocate body) s fn t →
      Ends (getter origin fn) t (.normal (.object target)) u → Setup s origin body u
  | write : body ≠ .strictGetter → Ends (allocate body) s fn t →
      Ends (write origin fn) t (.normal true) u → Setup s origin body u

theorem allocated {s fn t body} :
    Ends (allocate body) s fn t ↔ method s body = (fn,t) := by
  rw [allocate,ImmutableMachine.action,Option.some.injEq]

theorem setup {s origin body t} : Setup s origin body t ↔ Installed s origin body t := by
  constructor
  · intro h
    cases h with
    | getter eq fn ok =>
      exact .byGetter eq (allocated.mp fn)
        (Properties.applyOne_iff.mp (ImmutableMachine.action.mp ok))
    | write ne fn ok =>
      exact .byAssignment ne (allocated.mp fn)
        (set_iff.mpr (ImmutableMachine.action.mp ok))
  · intro h
    cases h with
    | byGetter eq fn ok =>
      exact .getter eq (allocated.mpr fn)
        (ImmutableMachine.action.mpr (Properties.applyOne_iff.mpr ok))
    | byAssignment ne fn ok =>
      exact .write ne (allocated.mpr fn)
        (ImmutableMachine.action.mpr (set_iff.mp ok))

def serialize (strict : Bool) (v : V) (r : Option Replacer) :
    JSONEffect.Op Info (Option Values.Text) :=
  .read fun s =>
    let create : Code JSONBigInt.State V :=
      .action (fun h => some (reserve h r)) "reserve fresh identities"
    create.bind fun fn => .read fun t =>
      JSONSetupPlan.run (ops ⟨strict,s.nodes.length,r⟩ t) 2 0 v fn .undef

theorem serialized {strict s v r out} :
    JSONEffect.Emit (serialize strict v r) s out ↔ Serialized strict s v r out := by
  rw [JSONEffect.emitted,serialize,effect,Flow.Linear.sequence,Flow.Linear.action]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [effect,JSONSetupPlan.executed,JSONSetup.run_iff]
  rfl

end JsProof.JSCert.Registered.JSONBigHook
