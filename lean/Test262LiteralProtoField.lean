import Test262LiteralMethod
import ObjectPrototype
import ObjectDefineProperty
import Test262IntrinsicOwnMaterialize

/-!
Ordinary object initializers outside ParseJSON. The uncomputed colon form can change the prototype edge without touching any properties. A computed name uses CreateDataPropertyOrThrow even when its string value is __proto__. On a fresh, extensible receiver an inherited binding cannot block the ordinary definition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralProto
open Values (Text)
open Objects (Heap Object Descriptor ObjectId Key)
open GeneratorMeta (num flag key ascii fn unpack repack objectProto functionProto)
open LiteralMethod (Probe Closure Registry fresh own value retrieve)
open Objects.Properties (Fields Applied)
abbrev V := Objects.Value
def proto := ascii "__proto__"
def magic := Key.string proto

/-- A computed key is evaluated to the same string but is never a prototype setter. -/
def special (computed : Bool) (s : Text) : Bool := !computed && decide (s = proto)

def link {S : Type} (h : Heap S) (i : ObjectId) (p : Option ObjectId) : Option (Heap S) := do
  let (.normal true,t) ← Objects.Prototypes.set h i p | none
  pure t

def field {S : Type} (h : Heap S) (i : ObjectId) (computed : Bool) (s : Text) (v : V) :
    Option (Heap S) :=
  if special computed s then
    match v with
    | .primitive .null => link h i none
    | .object p => link h i (some p)
    | _ => some h
  else LiteralMethod.data h i (.string s) v

variable {S : Type} {h t : Heap S} {i : ObjectId} {o : Object}

theorem linked {p} (ok : link h i p = some t) :
    Objects.Prototypes.Modified h i p (.normal true,t) := by
  obtain ⟨⟨r,u⟩,done,ok⟩ := unpack ok
  cases r with
  | normal b => cases b <;> cases ok; exact Objects.Prototypes.set_sound done
  | _ => cases ok

theorem link_frame {p} (ok : link h i p = some t) (node : h.node i = some o) :
    t.node i = some {o with prototype := p} ∧ t.extra = h.extra ∧
    ∀ j, j ≠ i → t.node j = h.node j := by
  have step := linked ok
  have frame := step.frame node
  refine ⟨?_,frame.1,frame.2.1⟩
  cases step with
  | same hit eq =>
    cases Option.some.inj (hit.symm.trans node)
    cases eq
    exact node
  | change hit _ _ _ =>
    cases Option.some.inj (hit.symm.trans node)
    exact Objects.Prototypes.replace_hit node _

theorem definition {s v computed} (ordinary : special computed s = false)
    (ok : field h i computed s v = some t) :
    LiteralMethod.Defined h i (.string s) (.full (.fresh v)) t := by
  unfold field at ok
  rw [ordinary] at ok
  exact LiteralMethod.put_iff.mp ok

theorem shadows {k v} (node : h.node i = some o)
    (openObj : o.extensible = true) (absent : o.own (.string k) = none) (computed : Bool)
    (ordinary : special computed k = false) :
    ∃ t, field h i computed k v = some t ∧
      own t i (.string k) = some (.fresh v) ∧ t.extra = h.extra ∧
      (∀ j, j ≠ i → t.node j = h.node j) := by
  let d := Descriptor.fresh v
  let next := Objects.Properties.install o (.string k) d
  have applies : Applied o (.string k) (.full d) next := by
    refine ⟨d,⟨Objects.Properties.full_valid d,?_⟩,rfl⟩
    rw [absent]
    exact ⟨openObj,Objects.Properties.full_complete _⟩
  have put : LiteralMethod.Defined h i (.string k) (.full d) (h.setNode i next) :=
    ⟨o,next,node,applies,rfl⟩
  refine ⟨h.setNode i next,?_,?_,rfl,fun j ne => h.node_setNode_other ne next⟩
  · unfold field
    rw [ordinary]; exact LiteralMethod.put_iff.mpr put
  · unfold own
    rw [Heap.node_setNode node]
    exact Objects.Properties.install_own ..

theorem computed_is_own (node : h.node i = some o) (openObj : o.extensible = true)
    (missing : o.own magic = none) (v : V) :
    ∃ t, field h i true proto v = some t ∧ own t i magic = some (.fresh v) ∧
      t.extra = h.extra ∧ ∀ j, j ≠ i → t.node j = h.node j :=
  shadows node openObj missing true rfl

theorem special_object {p} (ok : field h i false proto (.object p) = some t)
    (node : h.node i = some o) :
    t.node i = some {o with prototype := some p} ∧ t.extra = h.extra ∧
      ∀ j, j ≠ i → t.node j = h.node j := link_frame ok node

theorem special_null (ok : field h i false proto (.primitive .null) = some t)
    (node : h.node i = some o) :
    t.node i = some {o with prototype := none} ∧ t.extra = h.extra ∧
      ∀ j, j ≠ i → t.node j = h.node j := link_frame ok node

theorem special_number (n : Nat) : field h i false proto (num n) = some h := rfl

end JsProof.Test262.LiteralProto
