import JSiteTypedDeclarations

/-!
Recover the actual Boolean stored by successful tests, including slot and
AST projections. A malformed primitive, e.g. a symbol in a data property,
can still fail conversion. Here a fault is not a false Boolean.
-/
namespace JsProof.JSCert.Typed.Stored
open Concrete Total Objects
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option Elab.async false
set_option backward.match.sparseCases false

theorem preferred : Produces "other_preftypes" [.t_preftype] .t_preftype := by
  apply unary r374
  intro x _ _ _
  let t := if x.tag == "preftype_number" then "preftype_string" else "preftype_number"
  change atom t = atom "preftype_string" ∨ atom t = atom "preftype_number"
  unfold t
  split
  · exact .inl rfl
  · exact .inr rfl

theorem boolean (b : Bool) : Stable .t_bool (flag b) := fun _ => ⟨b,rfl⟩

theorem ownKeysFlag (s l x : T) (e : Bool) : Stable .t_bool (ownKeys s l x e) := by
  unfold ownKeys
  split
  · exact boolean _
  · exact boolean false

set_option backward.match.sparseCases true in
theorem propertyFlag (s l a : T) (u : List Nat) :
    Stable .t_bool ((compute {} "object_property" [s,l,units u,a]).getD (.fault "object_property")) := by
  have step : ∃ b, heapOps "object_property" [s,l,units u,a] = some (flag b) := by
    change ∃ b, (match (getObj s l).atN 0 with
      | .obj o => some (flag (opt T.attr (o.own (.string u)) == a))
      | _ => some no) = some (flag b)
    split <;> exact ⟨_,rfl⟩
  obtain ⟨b,h⟩ := step
  unfold compute
  rw [h]
  exact boolean b

theorem partialBoolean (x : T) :
    Stable .t_bool ((compute {} "convert_value_to_boolean" [x]).getD (.fault "convert_value_to_boolean")) := by
  cases x with
  | val v =>
    cases v with
    | primitive d => exact boolean d.truth
    | object i => exact boolean true
    | symbol i => exact fault _ _
  | _ => exact fault _ _

theorem writableOption (f : Properties.Fields) : Stable (.opt .t_bool) (opt flag f.writable) := by
  cases read : f.writable with
  | none => exact ⟨fun _ _ => .inl rfl, fun _ el => nomatch el⟩
  | some b =>
    refine ⟨fun _ _ => .inr ⟨_,rfl⟩,?_⟩
    intro v el
    cases List.mem_singleton.mp el
    exact boolean b

theorem flagLt : Produces "<" [.t_int, .t_int] .t_bool := by
  apply assembled r48
  intro x0 h0 ok0 x1 h1 ok1
  obtain ⟨_,rfl⟩ := h0 ok0
  obtain ⟨_,rfl⟩ := h1 ok1
  exact boolean _

theorem flagLe : Produces "<=" [.t_int, .t_int] .t_bool := by
  apply assembled r49
  intro x0 h0 ok0 x1 h1 ok1
  obtain ⟨_,rfl⟩ := h0 ok0
  obtain ⟨_,rfl⟩ := h1 ok1
  exact boolean _

theorem flagGt : Produces ">" [.t_int, .t_int] .t_bool := by
  apply assembled r50
  intro x0 h0 ok0 x1 h1 ok1
  obtain ⟨_,rfl⟩ := h0 ok0
  obtain ⟨_,rfl⟩ := h1 ok1
  exact boolean _

theorem flagGe : Produces ">=" [.t_int, .t_int] .t_bool := by
  apply assembled r51
  intro x0 h0 ok0 x1 h1 ok1
  obtain ⟨_,rfl⟩ := h0 ok0
  obtain ⟨_,rfl⟩ := h1 ok1
  exact boolean _

theorem flagForall {a : Ty} : Produces "Forall" [(.predicate a), (.seq a)] .t_bool := by
  apply assembled r54
  intro x0 h0 ok0 x1 _ _
  obtain ⟨v,rfl⟩ := h0 ok0
  exact boolean _

theorem flagZnth {a : Ty} : Produces "ZNth" [.t_int, (.seq a), a] .t_bool := by
  apply assembled r73
  intro x0 h0 ok0 x1 _ _ x2 _ _
  obtain ⟨i,rfl⟩ := h0 ok0
  exact boolean _

theorem flagAttributesChangeAccessorOnNonConfigurable : Produces "attributes_change_accessor_on_non_configurable"
    [.t_attributes_accessor, .t_descriptor] .t_bool := by
  apply assembled r93
  intro x0 h0 ok0 x1 h1 ok1
  obtain ⟨_,_,_,_,rfl⟩ := h0 ok0
  obtain ⟨_,rfl⟩ := h1 ok1
  exact boolean _

theorem flagAttributesChangeDataOnNonConfigurable : Produces "attributes_change_data_on_non_configurable"
    [.t_attributes_data, .t_descriptor] .t_bool := by
  apply assembled r94
  intro x0 h0 ok0 x1 h1 ok1
  obtain ⟨_,_,_,_,rfl⟩ := h0 ok0
  obtain ⟨_,rfl⟩ := h1 ok1
  exact boolean _

theorem flagAttributesChangeEnumerableOnNonConfigurable : Produces "attributes_change_enumerable_on_non_configurable"
    [.t_attributes, .t_descriptor] .t_bool := by
  apply assembled r95
  intro x0 h0 ok0 x1 h1 ok1
  obtain ⟨_,rfl⟩ := h0 ok0
  obtain ⟨_,rfl⟩ := h1 ok1
  exact boolean _

theorem flagAttributesConfigurable : Produces "attributes_configurable" [.t_attributes] .t_bool := by
  apply assembled r96
  intro x0 h0 ok0
  obtain ⟨_,rfl⟩ := h0 ok0
  exact boolean _

theorem flagAttributesEnumerable : Produces "attributes_enumerable" [.t_attributes] .t_bool := by
  apply assembled r107
  intro x0 h0 ok0
  obtain ⟨_,rfl⟩ := h0 ok0
  exact boolean _

theorem flagAttributesIsData : Produces "attributes_is_data" [.t_attributes] .t_bool := by
  apply assembled r108
  intro x0 h0 ok0
  obtain ⟨_,rfl⟩ := h0 ok0
  exact boolean _

theorem flagAttributesWritable : Produces "attributes_writable" [.t_attributes] .t_bool := by
  apply assembled r111
  intro x0 h0 ok0
  obtain ⟨_,rfl⟩ := h0 ok0
  exact boolean _

theorem flagAttributesDataWritable : Produces "attributes_data_writable"
    [.t_attributes_data] .t_bool := by
  apply assembled r106
  intro x0 h0 ok0
  obtain ⟨_,_,_,_,rfl⟩ := h0 ok0
  exact boolean _

theorem flagDescriptorContains : Produces "descriptor_contains"
    [.t_descriptor, .t_descriptor] .t_bool := by
  apply assembled r158
  intro x0 h0 ok0 x1 h1 ok1
  obtain ⟨_,rfl⟩ := h0 ok0
  obtain ⟨_,rfl⟩ := h1 ok1
  exact boolean _

theorem flagDescriptorInconsistent : Produces "descriptor_inconsistent" [.t_descriptor] .t_bool := by
  apply assembled r159
  intro x0 h0 ok0
  obtain ⟨_,rfl⟩ := h0 ok0
  exact boolean _

theorem flagDescriptorIsAccessor : Produces "descriptor_is_accessor" [.t_descriptor] .t_bool := by
  apply assembled r163
  intro x0 h0 ok0
  obtain ⟨_,rfl⟩ := h0 ok0
  exact boolean _

theorem flagDescriptorIsData : Produces "descriptor_is_data" [.t_descriptor] .t_bool := by
  apply assembled r164
  intro x0 h0 ok0
  obtain ⟨_,rfl⟩ := h0 ok0
  exact boolean _

theorem flagDescriptorIsGeneric : Produces "descriptor_is_generic" [.t_descriptor] .t_bool := by
  apply assembled r165
  intro x0 h0 ok0
  obtain ⟨_,rfl⟩ := h0 ok0
  exact boolean _

theorem flagDescriptorWritable : Produces "descriptor_writable" [.t_descriptor] (.opt .t_bool) := by
  apply assembled r174
  intro x0 h0 ok0
  obtain ⟨f,rfl⟩ := h0 ok0
  exact writableOption f

theorem flagEqsection {a : Ty} : Produces "eqSection" [a] (.predicate a) := by
  apply formed r184
  intro x0 _ _
  exact fun _ => ⟨x0,rfl⟩

theorem flagExecutionCtxStrict : Produces "execution_ctx_strict" [.t_execution_ctx] .t_bool := by
  apply assembled r189
  intro x0 h0 ok0
  obtain ⟨l,v,t,b,rfl⟩ := h0 ok0
  exact boolean _

theorem flagFuncbodyIsStrict : Produces "funcbody_is_strict" [.t_funcbody] .t_bool := by
  apply assembled r291
  intro x0 h0 ok0
  cases h0 ok0 with
  | body _ _ program => cases program with
    | intro b _ _ => exact boolean b

theorem flagObjectProperty : Produces "object_property"
    [.t_state, .t_object_loc, .t_string, (.opt .t_attributes)] .t_bool := by
  apply assembled r356
  intro x0 _ _ x1 _ _ x2 _ _ x3 _ _
  cases x2 with
  | val v =>
    cases v with
    | primitive d =>
      cases d with
      | text u => exact propertyFlag x0 x1 x3 u
      | _ => exact fault _ _
    | _ => exact fault _ _
  | _ => exact fault _ _

theorem flagObjectRemProperty : Produces "object_rem_property"
    [.t_state, .t_object_loc, .t_string, .t_state] .t_bool := by
  apply assembled r360
  intro x0 _ _ x1 _ _ x2 _ _ x3 _ _
  cases x2 with
  | val v =>
    cases v with
    | primitive d =>
      cases d with
      | text u => exact boolean _
      | _ => exact fault _ _
    | _ => exact fault _ _
  | _ => exact fault _ _

theorem flagObjectSetProperty : Produces "object_set_property"
    [.t_state, .t_object_loc, .t_string, .t_attributes, .t_state] .t_bool := by
  apply assembled r364
  intro x0 _ _ x1 _ _ x2 _ _ x3 h3 ok3 x4 _ _
  obtain ⟨a,rfl⟩ := h3 ok3
  cases x2 with
  | val v =>
    cases v with
    | primitive d =>
      cases d with
      | text u => exact boolean _
      | _ => exact fault _ _
    | _ => exact fault _ _
  | _ => exact fault _ _

theorem flagProgIntroStrictness : Produces "prog_intro_strictness" [.t_prog] .t_bool := by
  apply assembled r446
  intro x0 h0 ok0
  cases h0 ok0 with
  | intro b _ _ => exact boolean b

theorem flagRefStrict : Produces "ref_strict" [.t_ref] .t_bool := by
  apply assembled r464
  intro x0 h0 ok0
  obtain ⟨a,b,c,rfl⟩ := h0 ok0
  exact boolean _

theorem flagObjectExtensible : Produces "object_extensible_" [.t_object] .t_bool := by
  apply assembled r338
  intro x0 h0 ok0
  obtain ⟨a,c,m,rfl⟩ := h0 ok0
  exact boolean _

end JsProof.JSCert.Typed.Stored
