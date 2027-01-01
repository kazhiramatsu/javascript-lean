import JSiteGate
import JSiteTypedApply

/-!
A conversion request establishes an ES5 value, stronger than an
uninterpreted raw payload. For a descriptor update, the earlier negated
error test permits exactly undefined or a raw object identifier. The
latter conclusion is used only for decoding the descriptor, not as a
substitute for checking callability in the heap.
-/
namespace JsProof.JSCert.Typed.Total.Site
open Concrete SiteModel Invariant Objects
set_option maxRecDepth 18000
set_option maxHeartbeats 4500000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem valueBool {s : T} (v : E .t_value) (h : Invariant.Value s v.val) :
    Fits (F.convert_value_to_boolean_1 v) := by
  obtain ⟨value,e⟩ := h.raw
  have clean : [v.val].all T.ok = true := by simp [h.clean]
  cases value with
  | symbol =>
    rw [e] at h
    cases h with | primitive p => cases p
  | object i =>
    exact represented (k:="convert_value_to_boolean") r154 clean
      (by rw [e]; rfl) (flagRep true)
  | primitive d =>
    exact represented (k:="convert_value_to_boolean") r154 clean
      (by rw [e]; rfl) (flagRep d.truth)

theorem entryBool (s : State) (c : Typed.Context) (v : E .t_value)
    (input : Invariant.At s.val c.val .t_ext_expr (F.spec_to_boolean_1 v).val) :
    Fits (F.convert_value_to_boolean_1 v) := by
  have hx := inputs "spec_to_boolean" [v.val] input.cleanCode
  have raw : (F.spec_to_boolean_1 v).val = .node "spec_to_boolean" [v.val] :=
    node_eq (k:="spec_to_boolean") r864 hx
  have code := input.code
  rw [raw] at code
  have fields := Negatives.exprOperands code (.group27 .spec_to_boolean_1) rfl
  cases fields with
  | args child _ => exact valueBool v (Negatives.codeValue input.state child)

theorem presentRaw {a : Ty} (x : E a) (ok : x.val.ok = true) :
    (F.Some_1 x).val = present x.val :=
  node_eq (k:="Some") (xs:=[x.val]) r70 (by simp [ok])

theorem readFlag (x : E .t_bool) (h : Fits x) :
    ∃ y, readOpt T.bool? (F.Some_1 x).val = some y := by
  obtain ⟨b,eq⟩ := shapeBool x h
  rw [presentRaw x (Rep.clean h),eq]
  exact ⟨some b,rfl⟩

theorem readValue (x : E .t_value) (h : Fits x) :
    ∃ y, readOpt T.value? (F.Some_1 x).val = some y := by
  obtain ⟨v,eq⟩ := shapeValue x h
  rw [presentRaw x (Rep.clean h),eq]
  exact ⟨some v,rfl⟩

theorem decodable (s : State) (x : E .t_value)
    (hs : s.val.ok = true) (hx : x.val.ok = true)
    (allowed : ¬ (F.is_callable_2 s x = F.false_0 ∧ x ≠ F.undef_0)) :
    x.val = undef ∨ ∃ i, x.val = loc i := by
  by_cases obj : x.val.ty = "object"
  · right
    cases e : x.val <;> rw [e] at obj <;> first | simp [T.ty] at obj | skip
    case val v =>
      cases v with
      | object i => exact ⟨i,rfl⟩
      | symbol => simp at obj
      | primitive d => cases d <;> simp at obj
  left
  have noCall : F.is_callable_2 s x = F.false_0 := by
    apply Subtype.ext
    have clean : [s.val,x.val].all T.ok = true := by simp [hs,hx]
    have eq : (F.is_callable_2 s x).val = flag ((callSlot s.val x.val).tag == "Some") :=
      compute_eq (k:="is_callable") r300 clean rfl
    rw [eq,callSlot,ite_eq_right (by simp [obj])]
    exact falseFlag.symm
  by_cases absent : x = F.undef_0
  · rw [absent]; exact undefValue
  · exact False.elim (allowed ⟨noCall,absent⟩)

theorem readAccessor (s : State) (x : E .t_value)
    (hs : s.val.ok = true) (hx : x.val.ok = true)
    (allowed : ¬ (F.is_callable_2 s x = F.false_0 ∧ x ≠ F.undef_0)) :
    ∃ y, readOpt T.acc? (F.Some_1 x).val = some y := by
  rw [presentRaw x hx]
  rcases decodable s x hs hx allowed with eq | ⟨i,eq⟩
  · rw [eq]; exact ⟨some none,rfl⟩
  · rw [eq]; exact ⟨some (some i),rfl⟩

theorem updateGet (s : State) (x : E .t_value) (d : E .t_descriptor)
    (hs : s.val.ok = true) (hx : x.val.ok = true) (hd : d.val.ok = true)
    (allowed : ¬ (F.is_callable_2 s x = F.false_0 ∧ x ≠ F.undef_0)) :
    Safe (F.descriptor_with_get_2 d (F.Some_1 x)) := by
  obtain ⟨f,hf⟩ := shapeDesc d (Stored.fieldsFits d hd)
  obtain ⟨y,hy⟩ := readAccessor s x hs hx allowed
  exact total_descriptor_with_get_2 d _ hd (total_Some_1 x hx).2 f hf y hy

theorem updateSet (s : State) (x : E .t_value) (d : E .t_descriptor)
    (hs : s.val.ok = true) (hx : x.val.ok = true) (hd : d.val.ok = true)
    (allowed : ¬ (F.is_callable_2 s x = F.false_0 ∧ x ≠ F.undef_0)) :
    Safe (F.descriptor_with_set_2 d (F.Some_1 x)) := by
  obtain ⟨f,hf⟩ := shapeDesc d (Stored.fieldsFits d hd)
  obtain ⟨y,hy⟩ := readAccessor s x hs hx allowed
  exact total_descriptor_with_set_2 d _ hd (total_Some_1 x hx).2 f hf y hy

theorem updateValue (d : E .t_descriptor) (x : E .t_value)
    (hd : d.val.ok = true) (hx : Fits x) :
    Safe (F.descriptor_with_value_2 d (F.Some_1 x)) := by
  obtain ⟨f,hf⟩ := shapeDesc d (Stored.fieldsFits d hd)
  obtain ⟨y,hy⟩ := readValue x hx
  exact total_descriptor_with_value_2 d _ hd (total_Some_1 x (Rep.clean hx)).2 f hf y hy

theorem updateEnumerable (d : E .t_descriptor) (x : E .t_bool)
    (hd : d.val.ok = true) (hx : Fits x) :
    Safe (F.descriptor_with_enumerable_2 d (F.Some_1 x)) := by
  obtain ⟨f,hf⟩ := shapeDesc d (Stored.fieldsFits d hd)
  obtain ⟨y,hy⟩ := readFlag x hx
  exact total_descriptor_with_enumerable_2 d _ hd (total_Some_1 x (Rep.clean hx)).2 f hf y hy

theorem updateConfigurable (d : E .t_descriptor) (x : E .t_bool)
    (hd : d.val.ok = true) (hx : Fits x) :
    Safe (F.descriptor_with_configurable_2 d (F.Some_1 x)) := by
  obtain ⟨f,hf⟩ := shapeDesc d (Stored.fieldsFits d hd)
  obtain ⟨y,hy⟩ := readFlag x hx
  exact total_descriptor_with_configurable_2 d _ hd (total_Some_1 x (Rep.clean hx)).2 f hf y hy

theorem updateWritable (d : E .t_descriptor) (x : E .t_bool)
    (hd : d.val.ok = true) (hx : Fits x) :
    Safe (F.descriptor_with_writable_2 d (F.Some_1 x)) := by
  obtain ⟨f,hf⟩ := shapeDesc d (Stored.fieldsFits d hd)
  obtain ⟨y,hy⟩ := readFlag x hx
  exact total_descriptor_with_writable_2 d _ hd (total_Some_1 x (Rep.clean hx)).2 f hf y hy

end JsProof.JSCert.Typed.Total.Site
