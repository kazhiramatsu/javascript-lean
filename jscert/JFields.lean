import JData
namespace JsProof.JSCert.Concrete
open Objects Objects.Properties
set_option maxHeartbeats 5000000
def covers {α : Type} [BEq α] (x y : Option α) := y.isNone || x == y
def descriptors : String → List T → Option T
  | "attributes_data_of", [x] | "attributes_accessor_of", [x] | "full_descriptor_some", [x] => some x
  | "attributes_data_intro", [.val v,w,e,c] => some (.attr (.data v (w==yes) (e==yes) (c==yes)))
  | "attributes_accessor_intro", [g,s,e,c] => do
    return .attr (.accessor (← g.acc?) (← s.acc?) (e==yes) (c==yes))
  | "attributes_data_intro_constant", [.val v] => some (.attr (.data v false false false))
  | "attributes_data_intro_all_true", [.val v] => some (.attr (.fresh v))
  | "attributes_accessor_get", [.attr (.accessor g ..)] => some (acc g)
  | "attributes_accessor_set", [.attr (.accessor _ s ..)] => some (acc s)
  | "attributes_data_value", [.attr (.data v ..)] => some (.val v)
  | "attributes_configurable", [.attr a] => some (flag a.configurable)
  | "attributes_enumerable", [.attr a] => some (flag a.enumerable)
  | "attributes_is_data", [.attr a] => some (flag (Fields.full a).data)
  | "attributes_data_writable", [.attr a] | "attributes_writable", [.attr a] =>
    some (flag ((Fields.full a).writable.getD false))
  | "attributes_data_of_attributes_accessor", [.attr a] =>
    some (.attr (.data .undef false a.enumerable a.configurable))
  | "attributes_accessor_of_attributes_data", [.attr a] =>
    some (.attr (.accessor none none a.enumerable a.configurable))
  | "attributes_data_of_descriptor", [.fields f] =>
    some (.attr ({f with getter := none, setter := none} : Fields).complete)
  | "attributes_accessor_of_descriptor", [.fields f] =>
    some (.attr (.accessor (f.getter.getD none) (f.setter.getD none)
      (f.enumerable.getD false) (f.configurable.getD false)))
  | "attributes_update", [.attr a,.fields f] =>
    let d := if (Fields.full a).data then {f with getter := none, setter := none}
             else {f with value := none, writable := none}
    some (.attr (d.merge a))
  | "attributes_data_with_value", [.attr a,.val v] => some (.attr (Fields.merge {value := some v} a))
  | "attributes_data_with_writable", [.attr a,b] => some (.attr (Fields.merge {writable := b.bool?} a))
  | "attributes_with_configurable", [.attr a,b] => some (.attr (Fields.merge {configurable := b.bool?} a))
  | "attributes_change_enumerable_on_non_configurable", [.attr a,.fields f] =>
    some (flag (!a.configurable && (f.configurable == some true || !covers (some a.enumerable) f.enumerable)))
  | "attributes_change_data_on_non_configurable", [.attr (.data v w _ c),.fields f] =>
    some (flag (!c && !w && (f.writable == some true || !covers (some v) f.value)))
  | "attributes_change_accessor_on_non_configurable", [.attr (.accessor g s _ c),.fields f] =>
    some (flag (!c && (!covers (some g) f.getter || !covers (some s) f.setter)))
  | "descriptor_intro", [v,w,g,s,e,c] => do
    return .fields {
      value := ← readOpt T.value? v, writable := ← readOpt T.bool? w,
      getter := ← readOpt T.acc? g, setter := ← readOpt T.acc? s,
      enumerable := ← readOpt T.bool? e, configurable := ← readOpt T.bool? c}
  | "descriptor_intro_empty", [] => some (.fields {})
  | "descriptor_intro_data", [.val v,w,e,c] =>
    some (.fields (.full (.data v (w==yes) (e==yes) (c==yes))))
  | "descriptor_of_attributes", [.attr a] => some (.fields (.full a))
  | "descriptor_is_data", [.fields f] => some (flag f.data)
  | "descriptor_is_accessor", [.fields f] => some (flag f.accessor)
  | "descriptor_is_generic", [.fields f] => some (flag (!f.data && !f.accessor))
  | "descriptor_inconsistent", [.fields f] => some (flag (!f.valid))
  | "descriptor_contains", [.fields a,.fields b] =>
    some (flag (covers a.value b.value && covers a.writable b.writable && covers a.getter b.getter &&
      covers a.setter b.setter && covers a.enumerable b.enumerable && covers a.configurable b.configurable))
  | "descriptor_value", [.fields f] => some (opt T.val f.value)
  | "descriptor_writable", [.fields f] => some (opt flag f.writable)
  | "descriptor_with_get", [.fields f,x] => do return .fields {f with getter := ← readOpt T.acc? x}
  | "descriptor_with_set", [.fields f,x] => do return .fields {f with setter := ← readOpt T.acc? x}
  | "descriptor_with_value", [.fields f,x] => do return .fields {f with value := ← readOpt T.value? x}
  | "descriptor_with_writable", [.fields f,x] => do return .fields {f with writable := ← readOpt T.bool? x}
  | "descriptor_with_configurable", [.fields f,x] => do return .fields {f with configurable := ← readOpt T.bool? x}
  | "descriptor_with_enumerable", [.fields f,x] => do return .fields {f with enumerable := ← readOpt T.bool? x}
  | _,_ => none
end JsProof.JSCert.Concrete
