import JSiteTypedShape

namespace JsProof.JSCert.Typed.Stored
open Concrete Total Objects SiteModel
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option backward.match.sparseCases false

variable {a b c d s : Ty} {k : String}

theorem unary (r : route k 1 = some (k,1,"compute"))
    (f : ∀ x, Stable a x → x.ok = true → Stable s ((compute {} k [x]).getD (.fault k))) :
    Produces k [a] s := by
  intro _ args
  cases args with
  | @cons _ x _ _ h t =>
    cases t
    exact computed (xs:=[x]) r (fun ok => f x h (Site.first ok))

theorem binary (r : route k 2 = some (k,2,"compute"))
    (f : ∀ x y, Stable a x → Stable b y → x.ok = true → y.ok = true →
      Stable s ((compute {} k [x,y]).getD (.fault k))) :
    Produces k [a,b] s := by
  intro _ args
  cases args with
  | @cons _ x _ _ h t =>
    cases t with
    | @cons _ y _ _ g u =>
      cases u
      exact computed (xs:=[x,y]) r (fun ok => f x y h g (Site.first ok) (Site.first (Site.rest ok)))

theorem triple (r : route k 3 = some (k,3,"compute"))
    (f : ∀ x y z, Stable s ((compute {} k [x,y,z]).getD (.fault k))) :
    Produces k [a,b,c] s := by
  intro _ args
  cases args with
  | @cons _ x _ _ _ t =>
    cases t with
    | @cons _ y _ _ _ u =>
      cases u with
      | @cons _ z _ _ _ v =>
        cases v
        exact computed (xs:=[x,y,z]) r (fun _ => f x y z)

theorem four (r : route k 4 = some (k,4,"compute"))
    (f : ∀ w x y z, Stable s ((compute {} k [w,x,y,z]).getD (.fault k))) :
    Produces k [a,b,c,d] s := by
  intro _ args
  cases args with
  | @cons _ w _ _ _ t =>
    cases t with
    | @cons _ x _ _ _ u =>
      cases u with
      | @cons _ y _ _ _ v =>
        cases v with
        | @cons _ z _ _ _ rest =>
          cases rest
          exact computed (xs:=[w,x,y,z]) r (fun _ => f w x y z)

theorem typedTriple (r : route k 3 = some (k,3,"compute"))
    (f : ∀ x y z, Stable a x → Stable b y → Stable c z →
       x.ok = true → y.ok = true → z.ok = true →
       Stable s ((compute {} k [x,y,z]).getD (.fault k))) :
    Produces k [a,b,c] s := by
  intro _ args
  cases args with
  | @cons _ x _ _ hx tail =>
    cases tail with
    | @cons _ y _ _ hy tail =>
      cases tail with
      | @cons _ z _ _ hz tail =>
        cases tail
        exact computed (xs:=[x,y,z]) r (fun ok => f x y z hx hy hz
          (Site.first ok) (Site.first (Site.rest ok)) (Site.first (Site.rest (Site.rest ok))))

theorem makeRef (x : T) (u : List Nat) (z : Bool) : Stable .t_ref (.node "ref" [x,units u,flag z]) :=
  fun _ => ⟨x,u,z,rfl⟩
theorem makeRes (x y z : T) : Stable .t_res (.node "res" [x,y,z]) := fun _ => ⟨x,y,z,rfl⟩

theorem envRef : Produces "ref_create_env_loc" [.t_env_loc,.t_string,.t_bool] .t_ref :=
  typedTriple r456 fun x y z _ hy hz _ ok good => by
    obtain ⟨u,rfl⟩ := hy ok
    obtain ⟨b,rfl⟩ := hz good
    exact makeRef (.node "ref_base_type_env_loc" [x]) u b

theorem valueRef : Produces "ref_create_value" [.t_value,.t_string,.t_bool] .t_ref :=
  typedTriple r457 fun x y z _ hy hz _ ok good => by
    obtain ⟨u,rfl⟩ := hy ok
    obtain ⟨b,rfl⟩ := hz good
    exact makeRef (.node "ref_base_type_value" [x]) u b

theorem fullRes : Produces "res_intro" [.t_restype,.t_resvalue,.t_label] .t_res :=
  triple r470 fun x y z => makeRes x (asVal y) z

theorem breakRes : Produces "res_break" [.t_label] .t_res :=
  unary r467 fun l _ _ => makeRes (atom "restype_break") emptyRV l

theorem continueRes : Produces "res_continue" [.t_label] .t_res :=
  unary r468 fun l _ _ => makeRes (atom "restype_continue") emptyRV l

theorem normalRes : Produces "res_normal" [.t_resvalue] .t_res :=
  unary r472 fun x _ _ => makeRes (atom "restype_normal") (asVal x) emptyLab

theorem emptyRes : Produces "res_empty" [] .t_res := by
  intro _ args
  cases args
  exact computed (xs:=[]) r469 (fun _ => makeRes (atom "restype_normal") emptyRV emptyLab)

theorem returnRes : Produces "res_return" [.t_resvalue] .t_res :=
  unary r474 fun x _ _ => makeRes (atom "restype_return") (asVal x) emptyLab

theorem throwRes : Produces "res_throw" [.t_resvalue] .t_res :=
  unary r475 fun x _ _ => makeRes (atom "restype_throw") (asVal x) emptyLab

theorem overwriteRes : Produces "res_overwrite_value_if_empty" [.t_resvalue,.t_res] .t_res := by
  apply binary r473
  intro v x _ stable _ ok
  change Stable .t_res (if x.atN 1 == emptyRV then x.replaceAt 1 v else x)
  split
  · obtain ⟨a,b,c,rfl⟩ := stable ok
    exact makeRes a v c
  · exact stable

theorem makeData (v : Objects.Value) (w e c : Bool) :
    Stable .t_attributes_data (.attr (.data v w e c)) := fun _ => ⟨v,w,e,c,rfl⟩
theorem makeAccessor (g s : Option Nat) (e c : Bool) :
    Stable .t_attributes_accessor (.attr (.accessor g s e c)) := fun _ => ⟨g,s,e,c,rfl⟩
theorem makeAttr (v : Objects.Descriptor) : Stable .t_attributes (.attr v) := fun _ => ⟨v,rfl⟩

theorem data : Produces "attributes_data_intro" [.t_value,.t_bool,.t_bool,.t_bool] .t_attributes_data := by
  apply four r97
  intro v w e c
  cases v with
  | val v => exact makeData v (w == yes) (e == yes) (c == yes)
  | _ => exact fault _ "attributes_data_intro"

theorem fresh : Produces "attributes_data_intro_all_true" [.t_value] .t_attributes_data := by
  apply unary r98
  intro v _ _
  cases v with
  | val v => exact makeData v true true true
  | _ => exact fault _ "attributes_data_intro_all_true"

theorem constant : Produces "attributes_data_intro_constant" [.t_value] .t_attributes_data := by
  apply unary r99
  intro v _ _
  cases v with
  | val v => exact makeData v false false false
  | _ => exact fault _ "attributes_data_intro_constant"

theorem accessor : Produces "attributes_accessor_intro" [.t_value,.t_value,.t_bool,.t_bool]
    .t_attributes_accessor := by
  apply four r88
  intro g s e c
  have hn : numeric "attributes_accessor_intro" [g,s,e,c] = none := rfl
  have hd : descriptors "attributes_accessor_intro" [g,s,e,c] =
      (g.acc?.bind fun a => s.acc?.bind fun b =>
        some (T.attr (.accessor a b (e == yes) (c == yes)))) := rfl
  unfold compute
  rw [hn,hd]
  cases g.acc? with
  | none => exact fault _ "attributes_accessor_intro"
  | some a =>
    cases s.acc? with
    | none => exact fault _ "attributes_accessor_intro"
    | some b => exact makeAccessor a b (e == yes) (c == yes)

theorem eraseData : Produces "attributes_data_of" [.t_attributes_data] .t_attributes := by
  apply unary r100
  intro x h ok
  obtain ⟨a,w,e,c,rfl⟩ := h ok
  exact makeAttr (.data a w e c)

theorem eraseAccessor : Produces "attributes_accessor_of" [.t_attributes_accessor] .t_attributes := by
  apply unary r89
  intro x h ok
  obtain ⟨g,s,e,c,rfl⟩ := h ok
  exact makeAttr (.accessor g s e c)

theorem swapData : Produces "attributes_data_of_attributes_accessor"
    [.t_attributes_accessor] .t_attributes_data := by
  apply unary r101
  intro x h ok
  obtain ⟨_,_,e,c,rfl⟩ := h ok
  exact makeData .undef false e c

theorem swapAccessor : Produces "attributes_accessor_of_attributes_data"
    [.t_attributes_data] .t_attributes_accessor := by
  apply unary r90
  intro x h ok
  obtain ⟨_,_,e,c,rfl⟩ := h ok
  exact makeAccessor none none e c

theorem dataFromDescriptor : Produces "attributes_data_of_descriptor" [.t_descriptor]
    .t_attributes_data := by
  apply unary r102
  intro x _ _
  cases x with
  | fields f =>
    exact makeData (f.value.getD .undef) (f.writable.getD false)
      (f.enumerable.getD false) (f.configurable.getD false)
  | _ => exact fault _ "attributes_data_of_descriptor"

theorem accessorFromDescriptor : Produces "attributes_accessor_of_descriptor" [.t_descriptor]
    .t_attributes_accessor := by
  apply unary r91
  intro x _ _
  cases x with
  | fields f =>
    exact makeAccessor (f.getter.getD none) (f.setter.getD none)
      (f.enumerable.getD false) (f.configurable.getD false)
  | _ => exact fault _ "attributes_accessor_of_descriptor"

theorem changeData : Produces "attributes_data_with_value" [.t_attributes_data,.t_value]
    .t_attributes_data := by
  apply binary r104
  intro x y h _ ok _
  obtain ⟨_,w,e,c,rfl⟩ := h ok
  cases y with
  | val v => exact makeData v w e c
  | _ => exact fault _ "attributes_data_with_value"

theorem changeWrite : Produces "attributes_data_with_writable" [.t_attributes_data,.t_bool]
    .t_attributes_data := by
  apply binary r105
  intro x b h _ ok _
  obtain ⟨v,w,e,c,rfl⟩ := h ok
  exact makeData v (b.bool?.getD w) e c

theorem changeConfig : Produces "attributes_with_configurable" [.t_attributes,.t_bool]
    .t_attributes := by
  apply binary r110
  intro x b h _ ok _
  obtain ⟨d,rfl⟩ := h ok
  exact makeAttr (Objects.Properties.Fields.merge {configurable := b.bool?} d)

theorem update : Produces "attributes_update" [.t_attributes,.t_descriptor] .t_attributes := by
  apply binary r109
  intro x y h _ ok _
  obtain ⟨d,rfl⟩ := h ok
  cases y with
  | fields f =>
    let v := if (Objects.Properties.Fields.full d).data then {f with getter := none, setter := none}
             else {f with value := none, writable := none}
    exact makeAttr (v.merge d)
  | _ => exact fault _ "attributes_update"

end JsProof.JSCert.Typed.Stored
