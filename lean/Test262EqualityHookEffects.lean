import Test262EqualityHookRealm

/-!
Postconditions of default-hint conversion on any heap with the designated own descriptor. An abrupt getter ends lookup before any method call. An abrupt method and a method returning an object preserve the respective effects. A captured arguments object is fresh and has two required own properties.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EqualityHook
open Values (Text Number)
open GeneratorMeta (V key ascii num str flag unpack repack)
open Objects (ObjectId Object Descriptor Heap Key)
open AnnexProperty (allowed permit)

open Objects.Conversion.Exotic (conclude Converts run_iff)

def observed (body : Body) (h : World) : Outcome :=
  match body with
  | .getter => getter 2 target [] h
  | _ => conclude (method body h target [defaultArg])

def convert (body : Body) (h : World) :=
  Objects.Conversion.Exotic.run (ops body) symbol h none target

theorem convert_iff : convert body h = some out ↔ Converts (ops body) symbol h none target out :=
  run_iff

theorem read_own (rig : Rig body h) :
    Objects.Get getter h 1 hookKey target 1
      (Objects.readDescriptor getter h target (some body.descriptor)) := by
  apply Objects.get_iff.mpr
  rw [Objects.get,rig]
  rfl

theorem method_read (rig : Rig body h) (data : body.descriptor = .fresh function) :
    Objects.Get getter h 1 hookKey target 1 (.normal function,h) := by
  have hit := read_own rig
  rw [data] at hit
  exact hit

theorem getter_throws (rig : Rig .getter h) :
    Objects.Get getter h 1 hookKey target 1
      (fail (World.push h (.getter 2 target []))) := read_own rig

theorem actual (rig : Rig body h) :
    Converts (ops body) symbol h none target (observed body h) := by
  cases body with
  | getter => exact Objects.Conversion.Exotic.FromObject.thrown (Objects.get_iff.mp (getter_throws rig))
  | _ =>
    exact Objects.Conversion.Exotic.FromObject.called
      (Objects.get_iff.mp (method_read rig rfl)) rfl rfl rfl

theorem precise (rig : Rig body h) (ok : Converts (ops body) symbol h none target out) :
    out = observed body h := ok.unique (actual rig)

theorem getter_effect (ok : Converts (ops .getter) symbol h none target out)
    (rig : Rig .getter h) : out.1 = .throwValue (.object h.nodes.length) ∧
    out.2.extra.trace = h.extra.trace ++ [.getter 2 target []] ∧
    h.node h.nodes.length = none ∧ out.2.node h.nodes.length = some error := by
  rw [precise rig ok]
  exact ⟨rfl,rfl,h.allocate_fresh error,h.node_allocate error⟩

theorem throw_effect (ok : Converts (ops .throwing) symbol h none target out)
    (rig : Rig .throwing h) : out.1 = .throwValue (.object h.nodes.length) ∧
    out.2.extra.trace = h.extra.trace ++ [.invoke target [defaultArg]] ∧
    h.node h.nodes.length = none ∧ out.2.node h.nodes.length = some error := by
  rw [precise rig ok]
  exact ⟨rfl,rfl,h.allocate_fresh error,h.node_allocate error⟩

theorem returned_object (ok : Converts (ops .relay) symbol h none target out)
    (rig : Rig .relay h) (value : h.extra.ret = .object i) :
    out = (.typeError,World.push h (.invoke target [defaultArg])) := by
  rw [precise rig ok]
  change conclude (.normal h.extra.ret,World.push h (.invoke target [defaultArg])) = _
  rw [value]; rfl

theorem primitive (ok : Converts (ops .relay) symbol h none target out)
    (rig : Rig .relay h) (p : Objects.Conversion.IsPrimitive h.extra.ret) :
    out = (.normal h.extra.ret,World.push h (.invoke target [defaultArg])) := by
  rw [precise rig ok]
  change conclude (.normal h.extra.ret,World.push h (.invoke target [defaultArg])) = _
  cases v : h.extra.ret with
  | object => rw [v] at p; cases p
  | symbol | primitive => rfl

theorem expected_hint (ok : Converts (ops (.hint (ascii "default"))) symbol h none target out)
    (rig : Rig (.hint (ascii "default")) h) : out.1 = .normal (num 1) ∧
    out.2.extra.count = h.extra.count+1 ∧ out.2.extra.trace =
      (h.extra.trace ++ [.invoke target [defaultArg]]) ++ [.asserted defaultArg defaultArg] := by
  rw [precise rig ok]
  exact ⟨rfl,rfl,rfl⟩

def argumentsObject : Object :=
  {blank with properties := [(key "length",.data (num 1) true false true),
    (Objects.Assign.indexKey 0,.fresh defaultArg)]}

theorem recorded (ok : Converts (ops .record) symbol h none target out)
    (rig : Rig .record h) : out.1 = .normal .undef ∧
    out.2.extra.count = h.extra.count+1 ∧ out.2.extra.thisVal = target ∧
    out.2.extra.trace = h.extra.trace ++ [.invoke target [defaultArg]] ∧
    ∃ id, out.2.extra.arguments = some id ∧ h.node id = none ∧
      Objects.Get getter out.2 id (key "length") (.object id) 1 (.normal (num 1),out.2) ∧
      Objects.Get getter out.2 id (Objects.Assign.indexKey 0) (.object id) 1
        (.normal defaultArg,out.2) := by
  rw [precise rig ok]
  refine ⟨rfl,rfl,rfl,rfl,h.nodes.length,rfl,h.allocate_fresh argumentsObject,?_,?_⟩
  · exact ⟨_,.own (h.node_allocate argumentsObject) rfl,.data⟩
  · exact ⟨_,.own (h.node_allocate argumentsObject) rfl,.data⟩

end JsProof.Test262.EqualityHook
