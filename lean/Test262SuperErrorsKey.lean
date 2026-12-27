import Test262SuperErrorsRealm

/-!
Computed-key expressions and ToPropertyKey are separate stages. The latter
must invoke the actual callable toString with the key object as receiver.
Both preserve a thrown object, including its identity.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SuperErrors
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open Objects.Compound.Property (Expression Hooks)
open SuperMethod (Host Scope Name)
open JsProof.Test262.Runtime (Lexeme)

def thrower (fn err : V) : Expression State := fun h => do
  let .object id := fn | none
  guard (ObjectBox.callable h id)
  return (.throwValue err,h)

def operations (fn receiver err : V) : Conversion.Operations State :=
  { CompoundAccess.conversion fn receiver (.failed .harness) with
    call := fun h target self args => do
      guard (args.isEmpty && decide (target = fn) && decide (self = receiver))
      thrower fn err h }

theorem thrown_by_key {fn receiver err target self : V} {h t : World} {args : List V}
    {result : Objects.Completion V}
    (ok : (operations fn receiver err).call h target self args = some (result,t)) :
    args = [] ∧ target = fn ∧ self = receiver ∧
      result = .throwValue err ∧ t = h := by
  dsimp only [operations] at ok
  obtain ⟨_,check,ran⟩ := unpack ok
  have guards := guarded check
  rw [Bool.and_eq_true,Bool.and_eq_true] at guards
  cases fn <;> try cases ran
  obtain ⟨_,_,done⟩ := unpack ran
  cases done
  have empty := guards.1.1
  exact ⟨(by cases args <;> first | rfl | cases empty),
    of_decide_eq_true guards.1.2,of_decide_eq_true guards.2,rfl,rfl⟩

structure Plan where
  scope : Scope
  heap : World
  index : Expression State
  ops : Conversion.Operations State
  thrown : Option V

def prepare (host : Host) (strict : Bool) : Fault → Option Plan
  | .nullBase name => do
    let (s,h) ← frame host true strict initial
    return ⟨s,h,name.index,Compound.conversion,none⟩
  | .absent => do
    let (s,h) ← frame host false strict initial
    return ⟨s,h,AssignmentVariable.read s.strict "test262unresolvable",Compound.conversion,none⟩
  | .direct => do
    let (err,h) ← fresh initial testCtor
    let (fn,t) := ObjectBox.generated h .undef
    let (s,w) ← frame host false strict t
    return ⟨s,w,thrower fn err,Compound.conversion,some err⟩
  | .conversion => do
    let (err,h) ← fresh initial testCtor
    let (fn,t) := ObjectBox.generated h .undef
    let (obj,u) := ObjectBox.literalObject t [(key "toString",fn)]
    let (s,w) ← frame host false strict u
    return ⟨s,w,constant obj,operations fn obj err,some err⟩

def Plan.resolve (p : Plan) := SuperRef.resolve p.scope.home p.scope.receiver p.index p.heap
def Plan.evaluate (p : Plan) :=
  SuperRef.evaluate (CompoundAccess.hooks p.ops) p.scope.home p.scope.receiver p.index p.heap

def expression (p : Plan) : Option (Outcome State V) := do
  let (.throwValue e,t) ← p.index p.heap | none
  return (.throwValue e,t)

def nullBase (p : Plan) : Option (Outcome State V) := do
  let (.normal ref,t) ← p.resolve | none
  guard (decide (ref.base = .primitive .null))
  return (.typeError,t)

def conversion (p : Plan) : Option (Outcome State V) := do
  let (.normal ref,t) ← p.resolve | none
  let .object _ := ref.base | none
  let .object k := ref.name | none
  let (.throwValue e,w) ← Conversion.Exotic.run p.ops 11 t (some .string) (.object k) | none
  return (.throwValue e,w)

def failure (p : Plan) : Fault → Option (Outcome State V)
  | .nullBase _ => nullBase p
  | .direct | .absent => expression p
  | .conversion => conversion p

inductive Stage (p : Plan) : Fault → Outcome State V → Prop where
  | null {ref : SuperRef.Pending} {t : World} {name : Name} :
    p.resolve = some (.normal ref,t) → ref.base = .primitive .null →
    Stage p (.nullBase name) (.typeError,t)
  | index {fault : Fault} {err : V} {t : World} :
    (fault = .direct ∨ fault = .absent) →
    p.index p.heap = some (.throwValue err,t) →
    Stage p fault (.throwValue err,t)
  | convert {ref : SuperRef.Pending} {t w : World} {base k : ObjectId} {err : V} :
    p.resolve = some (.normal ref,t) → ref.base = .object base → ref.name = .object k →
    Conversion.Exotic.Converts p.ops 11 t (some .string) (.object k) (.throwValue err,w) →
    Stage p .conversion (.throwValue err,w)

variable {p : Plan} {f : Fault} {out : Outcome State V}

theorem expression_step (kind : f = .direct ∨ f = .absent) (ok : expression p = some out) :
    Stage p f out := by
  obtain ⟨⟨status,_⟩,ran,done⟩ := unpack ok
  cases status <;> cases done
  exact .index kind ran

theorem failure_iff : failure p f = some out ↔ Stage p f out := by
  constructor
  · intro ok
    cases f with
    | direct => exact expression_step (.inl rfl) ok
    | absent => exact expression_step (.inr rfl) ok
    | nullBase name =>
      unfold failure nullBase at ok
      obtain ⟨⟨status,_⟩,resolved,rest⟩ := unpack ok
      cases status <;> try cases rest
      obtain ⟨_,kind,done⟩ := unpack rest
      cases done
      exact .null resolved (of_decide_eq_true (guarded kind))
    | conversion =>
      unfold failure conversion at ok
      obtain ⟨⟨status,_⟩,resolved,rest⟩ := unpack ok
      cases status with
      | normal ref =>
        cases ref with
        | mk base key self =>
          cases base <;> try cases rest
          cases key <;> try cases rest
          obtain ⟨⟨v,_⟩,hit,done⟩ := unpack rest
          cases v <;> cases done
          exact .convert resolved rfl rfl (Conversion.Exotic.run_iff.mp hit)
      | _ => cases rest
  · intro ok
    cases ok with
    | null resolved h =>
      rw [failure,nullBase,resolved]
      dsimp only [Bind.bind,Option.bind]
      rw [h];rfl
    | index kind hit =>
      rcases kind with rfl|rfl <;> rw [failure,expression,hit] <;> rfl
    | convert resolved base name step =>
      rw [failure,conversion,resolved]
      dsimp only [Bind.bind,Option.bind]
      rw [base,name]
      dsimp only
      rw [Conversion.Exotic.run_iff.mpr step];rfl

theorem coerce_object (h : World) (id : ObjectId) :
    Lineage.coerce ObjectBox.realm h (.object id) = some (.normal id,h) := rfl

theorem Stage.evaluated (result : Stage p f out) : p.evaluate = some out := by
  unfold Plan.evaluate
  cases result with
  | null resolved h =>
    unfold Plan.resolve at resolved
    rw [SuperRef.evaluate,resolved]
    dsimp only [Objects.Compound.chain,Bind.bind,Option.bind,Outcome.bind,SuperRef.read]
    rw [h];rfl
  | index _ hit =>
    have abrupt : p.resolve = some _ :=
      SuperRef.key_raised (receiver := p.scope.receiver) (index := p.index)
        (home := p.scope.home) (self := .object p.scope.self) rfl hit
    unfold Plan.resolve at abrupt
    rw [SuperRef.evaluate,abrupt];rfl
  | convert resolved base name step =>
    unfold Plan.resolve at resolved
    rw [SuperRef.evaluate,resolved]
    dsimp only [Objects.Compound.chain,Bind.bind,Option.bind,Outcome.bind,SuperRef.read]
    rw [base,name]
    dsimp only [CompoundAccess.hooks,Objects.Compound.Property.key,CompoundAccess.toKey]
    rw [coerce_object]
    dsimp only
    rw [Conversion.Exotic.run_iff.mpr step];rfl
end JsProof.Test262.SuperErrors
