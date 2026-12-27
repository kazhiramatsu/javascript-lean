import Test262ClassFieldTrapFreeze

/-!
The descriptor argument is a fresh ordinary object. The forwarding
handler uses the public Reflect.defineProperty algorithm, converting
the object argument back to fields before targeting the real receiver.
Both the converted record and the object identity are checked.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassFieldTrap
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open Objects.ClassDefinition (Pending Start fillVia FilledVia)
open JsProof.Test262.Runtime (Lexeme)
open CompoundAccess (plain)

open Objects.Properties (Fields toDescriptor applyOne defineProperty applyOne_iff)

def attributes (h : World) (fields : Fields) : ObjectId × World :=
  h.allocate (IntrinsicOwn.materialize ObjectBox.Brand.ordinary.prototype fields.complete)

def support : Objects.Properties.Hooks State := ⟨plain.calls,ObjectBox.callable⟩

def reflect (h : World) (target : ObjectId) (k : Key) (fields : Fields) (desc : ObjectId) :
    Option (Outcome State Bool) := do
  let (.normal converted,t) ← toDescriptor support h h.nodes.length (.object desc) | none
  guard (decide (converted = fields))
  let (.normal (.primitive (.flag ok)),u) ← applyOne .reflect t target k converted | none
  return (.normal ok,u)

def Reflected (h : World) (target : ObjectId) (k : Key) (fields : Fields)
    (desc : ObjectId) (ok : Bool) (t : World) :=
  ∃ u, toDescriptor support h h.nodes.length (.object desc) = some (.normal fields,u) ∧
    Objects.Properties.Applies .reflect u target k fields (.normal (flag ok),t) ∧
    defineProperty .reflect support h h.nodes.length (.object target) k (.object desc) =
      some (.normal (flag ok),t)

variable {h t : World} {target desc : ObjectId} {k : Key} {fields : Fields} {v : V} {ok : Bool}

theorem fresh :
    IntrinsicOwn.Fresh h (attributes h (.full (.fresh v))).2 ObjectBox.Brand.ordinary.prototype
      (attributes h (.full (.fresh v))).1 (.fresh v) := by
  unfold attributes
  rw [Objects.Properties.full_complete]
  exact IntrinsicOwn.created _ _ _

theorem reflect_iff : reflect h target k fields desc = some (.normal ok,t) ↔
    Reflected h target k fields desc ok t := by
  constructor
  · intro done
    obtain ⟨⟨result,u⟩,conversion,done⟩ := unpack done
    cases result with
    | typeError | throwValue => cases done
    | normal d =>
      obtain ⟨_,eq,done⟩ := unpack done
      cases of_decide_eq_true (guarded eq)
      obtain ⟨⟨result,_⟩,applied,done⟩ := unpack done
      cases result with
      | normal x =>
        cases x with
        | symbol | object => cases done
        | primitive val =>
          cases val <;> cases done
          exact ⟨_,conversion,applyOne_iff.mp applied,by
            rw [Objects.Properties.after_conversion conversion];exact applied⟩
      | _ => cases done
  · rintro ⟨_,converted,applied,_⟩
    exact repack converted (repack (x := ()) (by rw [decide_eq_true (Eq.refl _)];rfl)
      (repack (applyOne_iff.mpr applied) rfl))

theorem Reflected.updates (r : Reflected h target k (.full (.fresh v)) desc true t) :
    ∃ o, t.node target = some o ∧ o.own k = some (.fresh v) := by
  obtain ⟨u,_,ok,_⟩ := r
  obtain ⟨_,_,node,written,_,state⟩ := Objects.Properties.Applies.success
    (m := .reflect) ok
  have built : ClassDefinition.Defined u target k (.fresh v) t := by
    rw [state]
    exact .write node written
  exact built.effect.1
end JsProof.Test262.ClassFieldTrap
