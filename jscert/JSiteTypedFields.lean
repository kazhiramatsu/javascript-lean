import JSiteTypedSteps

/-!
Successful descriptor helpers always build raw fields. Accessor decoding
can fail. The shape implication below deliberately leaves every rejection
in place, and never infers that the result is clean from its type.
-/
namespace JsProof.JSCert.Typed.Stored
open Concrete Total Objects SiteModel
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem field (f : Properties.Fields) : Stable .t_descriptor (.fields f) :=
  fun _ => ⟨_,rfl⟩

theorem blankFields : Produces "descriptor_intro_empty" [] .t_descriptor := by
  intro _ args
  cases args
  exact computed (xs:=[]) r162 (fun _ => field {})

theorem fullFields : Produces "descriptor_of_attributes" [.t_attributes] .t_descriptor := by
  apply unary r166
  intro x h ok
  obtain ⟨d,rfl⟩ := h ok
  exact field (.full d)

theorem dataFields : Produces "descriptor_intro_data" [.t_value,.t_bool,.t_bool,.t_bool] .t_descriptor := by
  apply four r161
  intro v w e c
  cases v with
  | val v => exact field (.full (.data v (w == yes) (e == yes) (c == yes)))
  | _ => exact fault _ "descriptor_intro_data"

theorem beginFields : Produces "descriptor_intro"
    [.opt .t_value,.opt .t_bool,.opt .t_value,.opt .t_value,.opt .t_bool,.opt .t_bool] .t_descriptor := by
  intro _ args
  cases args with
  | @cons _ v _ _ _ tail =>
    cases tail with
    | @cons _ w _ _ _ tail =>
      cases tail with
      | @cons _ g _ _ _ tail =>
        cases tail with
        | @cons _ s _ _ _ tail =>
          cases tail with
          | @cons _ e _ _ _ tail =>
            cases tail with
            | @cons _ c _ _ _ tail =>
              cases tail
              apply computed (xs:=[v,w,g,s,e,c]) r160
              intro _
              have num : numeric "descriptor_intro" [v,w,g,s,e,c] = none := rfl
              have desc : descriptors "descriptor_intro" [v,w,g,s,e,c] = (do
                return T.fields {
                  value := ← readOpt T.value? v, writable := ← readOpt T.bool? w,
                  getter := ← readOpt T.acc? g, setter := ← readOpt T.acc? s,
                  enumerable := ← readOpt T.bool? e, configurable := ← readOpt T.bool? c}) := rfl
              unfold compute
              rw [num,desc]
              cases readOpt T.value? v with
              | none => exact fault _ "descriptor_intro"
              | some val =>
                cases readOpt T.bool? w with
                | none => exact fault _ "descriptor_intro"
                | some wr =>
                  cases readOpt T.acc? g with
                  | none => exact fault _ "descriptor_intro"
                  | some get =>
                    cases readOpt T.acc? s with
                    | none => exact fault _ "descriptor_intro"
                    | some set =>
                      cases readOpt T.bool? e with
                      | none => exact fault _ "descriptor_intro"
                      | some en =>
                        cases readOpt T.bool? c with
                        | none => exact fault _ "descriptor_intro"
                        | some conf =>
                          exact field { value := val, writable := wr, getter := get,
                                        setter := set, enumerable := en, configurable := conf }

theorem modifyFields {k : String} {a : Ty} {α : Type} (rt : route k 2 = some (k,2,"compute"))
    (decode : T → Option α) (change : Properties.Fields → Option α → Properties.Fields)
    (apply : ∀ (f : Properties.Fields) (v : T),
      compute {} k [.fields f,v] = ((readOpt decode v).bind (fun x => some (.fields (change f x))) <|> none)) :
    Produces k [.t_descriptor,.opt a] .t_descriptor := by
  refine binary rt ?_
  intro x y hx _ ok _
  obtain ⟨f,rfl⟩ := hx ok
  rw [apply]
  cases readOpt decode y with
  | none => exact fault _ k
  | some r => exact field (change f r)

theorem changeConfigurable : Produces "descriptor_with_configurable" [.t_descriptor,.opt .t_bool] .t_descriptor :=
  modifyFields r168 T.bool? (fun f x => {f with configurable := x}) (fun _ _ => rfl)

theorem changeEnumerable : Produces "descriptor_with_enumerable" [.t_descriptor,.opt .t_bool] .t_descriptor :=
  modifyFields r169 T.bool? (fun f x => {f with enumerable := x}) (fun _ _ => rfl)

theorem changeGetter : Produces "descriptor_with_get" [.t_descriptor,.opt .t_value] .t_descriptor :=
  modifyFields r170 T.acc? (fun f x => {f with getter := x}) (fun _ _ => rfl)

theorem changeSetter : Produces "descriptor_with_set" [.t_descriptor,.opt .t_value] .t_descriptor :=
  modifyFields r171 T.acc? (fun f x => {f with setter := x}) (fun _ _ => rfl)

theorem changeValue : Produces "descriptor_with_value" [.t_descriptor,.opt .t_value] .t_descriptor :=
  modifyFields r172 T.value? (fun f x => {f with value := x}) (fun _ _ => rfl)

theorem changeWritable : Produces "descriptor_with_writable" [.t_descriptor,.opt .t_bool] .t_descriptor :=
  modifyFields r173 T.bool? (fun f x => {f with writable := x}) (fun _ _ => rfl)

end JsProof.JSCert.Typed.Stored
