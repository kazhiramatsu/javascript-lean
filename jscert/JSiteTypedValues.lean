import JSiteTypedStrings

/-!
A raw value is an Objects.Value, which can include a symbol in a data
descriptor. This fact suffices for record construction and projections.
It does not by itself justify conversion to a Boolean or establish that
a location is live in the current state.
-/
namespace JsProof.JSCert.Typed.Stored
open Concrete Total Objects Values
set_option maxRecDepth 16000
set_option maxHeartbeats 3900000
set_option Elab.async false
set_option backward.match.sparseCases false

theorem raw (v : Objects.Value) : Stable .t_value (.val v) := fun _ => ⟨v,rfl⟩

theorem primitive (d : Datum) : Stable .t_prim (.val (.primitive d)) := fun _ => ⟨d,rfl⟩

theorem optional {x : T} (value : Payload x) : Stable (.opt .t_value) x := by
  rcases value with rfl | ⟨v,rfl⟩
  · exact ⟨fun _ _ => .inl rfl, fun _ mem => nomatch mem⟩
  · refine ⟨fun _ _ => .inr ⟨_,rfl⟩,?_⟩
    intro y seen
    cases List.mem_singleton.mp seen
    exact raw _

theorem accessed (i : Option Nat) : Stable .t_value (acc i) := by
  cases i <;> exact raw _

theorem getter : Produces "attributes_accessor_get" [.t_attributes_accessor] .t_value := by
  apply unary r87
  intro x layout ok
  obtain ⟨g,_,_,_,rfl⟩ := layout ok
  exact accessed g

theorem setter : Produces "attributes_accessor_set" [.t_attributes_accessor] .t_value := by
  apply unary r92
  intro x layout ok
  obtain ⟨_,s,_,_,rfl⟩ := layout ok
  exact accessed s

theorem dataValue : Produces "attributes_data_value" [.t_attributes_data] .t_value := by
  apply unary r103
  intro x layout ok
  obtain ⟨v,_,_,_,rfl⟩ := layout ok
  exact raw v

theorem descriptorValue : Produces "descriptor_value" [.t_descriptor] (.opt .t_value) := by
  apply unary r167
  intro x layout ok
  obtain ⟨f,rfl⟩ := layout ok
  apply optional (x:=opt T.val f.value)
  cases f.value with
  | none => exact .inl rfl
  | some v => exact .inr ⟨v,rfl⟩

theorem receiverValue : Produces "execution_ctx_this_binding" [.t_execution_ctx] .t_value := by
  apply unary r190
  intro x layout ok
  obtain ⟨_,_,v,_,rfl⟩ := layout ok
  exact raw v

theorem protoValue : Produces "object_proto_" [.t_object] .t_value := by
  apply unary r358
  intro x layout ok
  obtain ⟨a,_,_,rfl,_⟩ := layout ok
  change Stable .t_value ((a.prototype.map loc).getD nullV)
  cases a.prototype <;> exact raw _

theorem boxedValue : Produces "object_prim_value_" [.t_object] (.opt .t_value) := by
  apply unary r353
  intro x layout ok
  exact optional (layout ok).payload

theorem objectValue : Produces "value_object" [.t_object_loc] .t_value := by
  apply unary r1015
  intro x layout ok
  obtain ⟨i,rfl⟩ := layout ok
  exact raw (.object i)

theorem primitiveValue : Produces "value_prim" [.t_prim] .t_value := by
  apply unary r1016
  intro x layout ok
  obtain ⟨d,rfl⟩ := layout ok
  exact raw (.primitive d)

theorem fromFlag : Produces "prim_bool" [.t_bool] .t_prim := by
  apply unary r437
  intro x layout ok
  obtain ⟨b,rfl⟩ := layout ok
  exact primitive (.flag b)

theorem fromNumber : Produces "prim_number" [.t_number] .t_prim := by
  apply unary r439
  intro x layout ok
  obtain ⟨n,rfl⟩ := layout ok
  exact primitive (.number n)

theorem fromString : Produces "prim_string" [.t_string] .t_prim := by
  apply unary r440
  intro x layout ok
  obtain ⟨u,rfl⟩ := layout ok
  exact primitive (.text u)

theorem fromLiteral : Produces "convert_literal_to_prim" [.t_literal] .t_prim := by
  apply unary r150
  intro x layout ok
  rcases layout ok with rfl|⟨k,d,rfl,_⟩
  · exact primitive .null
  · change Stable .t_prim (if k == "literal_null" then nullV else T.val (.primitive d))
    split
    · exact primitive .null
    · exact primitive d

theorem compared (b : Option Bool) : Stable .t_prim ((b.map flag).getD undef) := by
  cases b <;> exact primitive _

theorem comparison : Produces "inequality_test_primitive" [.t_prim,.t_prim] .t_prim := by
  apply binary r298
  intro x y lhs rhs ok good
  obtain ⟨a,rfl⟩ := lhs ok
  obtain ⟨b,rfl⟩ := rhs good
  cases a <;> cases b <;> first | exact compared _ | exact primitive _

end JsProof.JSCert.Typed.Stored
