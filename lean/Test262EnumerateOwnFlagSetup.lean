import ObjectDefineProperties
import ObjectDefineProperty
import Test262ForInGuardCount
import Test262AssignSyntax

/-!
The observable part of Object.prototype has two data properties.
Other intrinsic names are nonenumerable and are never read by these
programs. Attribute literals have only data and are read using the
ordinary ToPropertyDescriptor rule.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.EnumerateOwnFlag
open Values Objects
open Assignments (ascii)
open Objects.Properties (Hooks Field defineProperty defineProperties)

inductive Query where
  | owns | lists
  deriving Repr, Lean.ToExpr

def Query.method : Query → Key
  | .owns => .string (ascii "hasOwnProperty")
  | .lists => .string (ascii "propertyIsEnumerable")

def Query.id : Query → ObjectId
  | .owns => 4
  | .lists => 5

def Query.test (o : Object) (name : Text) : Query → Bool
  | .owns => (o.own (.string name)).isSome
  | .lists => ((o.own (.string name)).map Descriptor.enumerable).getD false

def standard : Object :=
  let proto := ({} : Object).put Query.owns.method (.data (.object Query.owns.id) true false true)
  proto.put Query.lists.method (.data (.object Query.lists.id) true false true)

def fresh : Object := {prototype := some 0}

def hooks : Hooks Unit := ⟨fun _ _ _ h => (.typeError,h),fun _ _ => false⟩

def dispatch (h : Heap Unit) (id : ObjectId) (q : Query) : Option Object := do
  let (.normal (.object fn),t) ← get hooks.call h id q.method (.object id) 4 | none
  if fn = q.id then (if t = h then t.node id else none) else none

def CallsQuery (h : Heap Unit) (id : ObjectId) (q : Query) (o : Object) : Prop :=
  Get hooks.call h id q.method (.object id) 4 (.normal (.object q.id),h) ∧ h.node id = some o

theorem dispatched {h id q o} (ok : dispatch h id q = some o) : CallsQuery h id q o := by
  unfold dispatch at ok
  obtain ⟨⟨completion,t⟩,read,ok⟩ := ForIn.unpack ok
  cases completion with
  | normal v =>
    cases v with
    | object fn =>
      change (if fn = q.id then (if t = h then t.node id else none) else none) = some o at ok
      by_cases same : fn = q.id
      · rw [ite_eq_left same] at ok
        subst fn
        by_cases keep : t = h
        · rw [ite_eq_left keep] at ok
          subst t
          exact ⟨get_iff.mpr read,ok⟩
        · rw [ite_eq_right keep] at ok
          cases ok
      · rw [ite_eq_right same] at ok
        cases ok
    | _ => cases ok
  | _ => cases ok

inductive Attr where
  | value (n : Nat)
  | enumerable (b : Bool)
  deriving Repr, Lean.ToExpr

def Attr.literal : Attr → Object
  | .value n => fresh.put Field.value.key (.fresh (.primitive (.number (.ofNat n))))
  | .enumerable b => fresh.put Field.enumerable.key (.fresh (.primitive (.flag b)))

structure Definition where
  many : Bool
  name : Text
  descriptor : Attr
  deriving Repr, Lean.ToExpr

def Definition.initial (d : Definition) : Heap Unit :=
  ⟨[standard,fresh,d.descriptor.literal,
    fresh.put (.string d.name) (.fresh (.object 2)),{},{}],()⟩

def define (d : Definition) :=
  if d.many then defineProperties hooks d.initial 3 1 3
  else defineProperty .object hooks d.initial 3 (.object 1) (.string d.name) (.object 2)

def Installed (d : Definition) (h : Heap Unit) : Prop :=
  if d.many then Objects.Properties.DefinesMany hooks d.initial 3 1 3 (.normal (.object 1),h)
  else ∃ fields t before after,
    Objects.Properties.toDescriptor hooks d.initial 3 (.object 2) = some (.normal fields,t) ∧
    fields.valid = true ∧ t.node 1 = some before ∧
    Objects.Properties.Applied before (.string d.name) fields after ∧
    h.node 1 = some after ∧ h = t.setNode 1 after

theorem installed {d h} (ok : define d = some (.normal (.object 1),h)) :
    Installed d h := by
  unfold Installed
  unfold define at ok
  cases src : d.many with
  | true =>
    rw [src] at ok
    exact Objects.Properties.defineProperties_iff.mp ok
  | false =>
    rw [src] at ok
    exact Objects.Properties.successful_definition ok

end JsProof.Test262.EnumerateOwnFlag
