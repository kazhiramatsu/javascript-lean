import Test262ModuleSourceRealm

/-!
Descriptor observations before and after the helper's write and delete
probes. The symbol accessor is deleted and restored before the caller
obtains its getter. A fresh realm is supplied for each module.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ModuleSourceRealm
open Objects Values
open GeneratorMeta (Store V str key num)

inductive Field where
  | length | name | prototype | constructor
  deriving DecidableEq, Repr

def Field.holder : Field → ObjectId
  | .constructor => abstractProto
  | _ => abstractCtor

def Field.slot : Field → DataProbe.Slot
  | .length => ⟨key "length",num 0,false,true⟩
  | .name => ⟨key "name",str "AbstractModuleSource",false,true⟩
  | .prototype => ⟨key "prototype",.object abstractProto,false,false⟩
  | .constructor => ⟨key "constructor",.object abstractCtor,true,true⟩

theorem Field.original (f : Field) : ∃ o, realm.node f.holder = some o ∧
    o.own f.slot.key = some f.slot.descriptor := by
  cases f with
  | length | name | prototype => exact ⟨ctor,rfl,rfl⟩
  | constructor => exact ⟨proto,rfl,rfl⟩

def Field.Probed (f : Field) := ∃ t,
    DataProbe.Outcome f.slot call realm f.holder t ∧ DataProbe.After f.slot realm f.holder t ∧
    ∀ u, DataProbe.Outcome f.slot call realm f.holder u → u = t

theorem Field.probed (f : Field) : f.Probed := by
  obtain ⟨o,node,own⟩ := f.original
  apply DataProbe.executes _ call node own
  · cases f <;> decide
  · cases f <;> decide

def erased := realm.setNode abstractProto (proto.erase tagKey)

def tagFields : Objects.Properties.Fields :=
  {enumerable := some false,configurable := some true,getter := some (some tagGetter),
    setter := some none}

structure TagProbed : Prop where
  own : proto.own tagKey = some tagDescriptor
  hidden : ¬ Properties.Enumerates realm abstractProto tagKey
  receiver : Get call realm abstractProto tagKey (.object abstractProto) 1 (.normal .undef,realm)
  deleted : Properties.delete realm abstractProto tagKey = some (.normal true,erased)
  absent : (proto.erase tagKey).own tagKey = none
  restored : Objects.Properties.Applied (proto.erase tagKey) tagKey tagFields proto
  sameHeap : erased.setNode abstractProto proto = realm
  getter : callable tagGetter = true
  primitive : call tagGetter (num 262) [] realm = (.normal .undef,realm)
  unbranded : call tagGetter (.object abstractProto) [] realm = (.normal .undef,realm)

theorem tag_probed : TagProbed := by
  refine ⟨rfl,?_,get_iff.mpr rfl,rfl,rfl,Objects.Properties.define_iff.mp rfl,rfl,rfl,rfl,rfl⟩
  intro h
  unfold tagKey at h
  cases h with
  | parent found missing _ =>
    have same : realm.node abstractProto = some proto := rfl
    cases Option.some.inj (same.symm.trans found)
    cases missing

end JsProof.Test262.ModuleSourceRealm
