import JSiteForms

/-!
Forward shape rules for the actual operation dispatch. A successful outer
tag does not imply that a computation produced a well formed operand.
Instead each rule derives the representation of a new value, using the
shapes of operands already available in the context.
-/
namespace JsProof.JSCert.Typed.Total.Site
open SiteModel Concrete Objects Values
set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

theorem represented {k : String} {xs : List T} {v : T} {a : Ty}
    (r : route k xs.length = some (k, xs.length, "compute"))
    (ok : xs.all T.ok = true) (e : compute {} k xs = some v)
    (h : Rep a v) : Rep a (op {} k xs) := by
  unfold route at r
  simpa [op, ok, r, e] using h

theorem flagRep (b : Bool) : Rep .t_bool (flag b) := by
  apply rep_iff.mpr
  refine ⟨by simp [flag, T.ok], ⟨b,rfl⟩, ?_⟩
  intro _ _ e
  cases e

theorem numberRep (n : Number) : Rep .t_number (num n) := by
  apply rep_iff.mpr
  refine ⟨by simp [num, T.ok], ⟨n,rfl⟩, ?_⟩
  intro _ _ e
  cases e

theorem stringRep (s : List Nat) : Rep .t_string (units s) := by
  apply rep_iff.mpr
  refine ⟨by simp [units,T.ok], ⟨s,rfl⟩, ?_⟩
  intro _ _ e
  cases e

theorem primRep (d : Datum) : Rep .t_prim (.val (.primitive d)) := by
  apply rep_iff.mpr
  refine ⟨by simp [T.ok], ⟨d,rfl⟩, ?_⟩
  intro _ _ e
  cases e

theorem dataRep (v : Objects.Value) (w e c : Bool) :
    Rep .t_attributes_data (.attr (.data v w e c)) := by
  apply rep_iff.mpr
  refine ⟨by simp [T.ok], ⟨v,w,e,c,rfl⟩, ?_⟩
  intro _ _ h
  cases h

theorem accessorRep (g s : Option Nat) (e c : Bool) :
    Rep .t_attributes_accessor (.attr (.accessor g s e c)) := by
  apply rep_iff.mpr
  refine ⟨by simp [T.ok], ⟨g,s,e,c,rfl⟩, ?_⟩
  intro _ _ h
  cases h

theorem descriptorRep (d : Objects.Properties.Fields) :
    Rep .t_descriptor (.fields d) := by
  apply rep_iff.mpr
  refine ⟨by simp [T.ok], ⟨d,rfl⟩, ?_⟩
  intro _ _ h
  cases h

theorem zeroRep : Fits F.sym44 :=
  represented (k:="0") (xs:=[]) r44 rfl rfl (.int 0)

theorem oneRep : Fits F.sym45 :=
  represented (k:="1") (xs:=[]) r45 rfl rfl (.int 1)

theorem maxWordRep : Fits F.sym46 :=
  represented (k:="4294967295") (xs:=[]) r46 rfl rfl (.int 4294967295)

theorem yesRep : Fits F.true_0 :=
  represented (k:="true") (xs:=[]) r996 rfl rfl (flagRep true)

theorem noRep : Fits F.false_0 :=
  represented (k:="false") (xs:=[]) r286 rfl rfl (flagRep false)

theorem undefRep : Fits F.undef_0 :=
  represented (k:="undef") (xs:=[]) r1012 rfl rfl (primRep .undef)

theorem emptyPrim : Fits F.prim_undef_0 :=
  represented (k:="prim_undef") (xs:=[]) r441 rfl rfl (primRep .undef)

theorem nullPrim : Fits F.prim_null_0 :=
  represented (k:="prim_null") (xs:=[]) r438 rfl rfl (primRep .null)

theorem literalRep {k : String} (r : route k 0 = some (k,0,"text"))
    (ok : (op {} k []).ok = true) : Rep .t_string (op {} k []) := by
  unfold route at r
  cases h : literals.find? (·.1 == k) with
  | none => simp [op, r, h, T.ok] at ok
  | some p =>
    rcases p with ⟨_,s⟩
    have w : Rep .t_string (text s) := stringRep _
    simpa [op, r, h] using w

theorem keepInt (x : E .t_int) (h : Fits x) : Fits (F.sym36 x) :=
  represented (k:="%Z") (xs:=[x.val]) r36 (by simp [Rep.clean h]) rfl h

theorem keepText (x : E .t_string) (h : Fits x) : Fits (F.sym37 x) :=
  represented (k:="%string") (xs:=[x.val]) r37 (by simp [Rep.clean h]) rfl h

theorem plusRep (x y : E .t_int) (h : Fits x) (g : Fits y) :
    Fits (F.sym40 x y) := by
  obtain ⟨i,e⟩ := shapeInt x h
  obtain ⟨j,f⟩ := shapeInt y g
  exact represented (k:="+") (xs:=[x.val,y.val]) r40
    (by simp [Rep.clean h,Rep.clean g]) (by rw [e,f]; rfl) (.int (i+j))

theorem minusRep (x y : E .t_int) (h : Fits x) (g : Fits y) :
    Fits (F.sym43 x y) := by
  obtain ⟨i,e⟩ := shapeInt x h
  obtain ⟨j,f⟩ := shapeInt y g
  exact represented (k:="-") (xs:=[x.val,y.val]) r43
    (by simp [Rep.clean h,Rep.clean g]) (by rw [e,f]; rfl) (.int (i-j))

theorem numberOfInt (x : E .t_int) (h : Fits x) :
    Fits (F.JsNumber_of_int_1 x) := by
  obtain ⟨i,e⟩ := shapeInt x h
  exact represented (k:="JsNumber.of_int") (xs:=[x.val]) r62
    (by simp [Rep.clean h]) (by rw [e]; rfl) (numberRep (.ofInt i))

theorem complement (x : E .t_int) (h : Fits x) :
    Fits (F.JsNumber_int32_bitwise_not_1 x) := by
  obtain ⟨i,e⟩ := shapeInt x h
  exact represented (k:="JsNumber.int32_bitwise_not") (xs:=[x.val]) r57
    (by simp [Rep.clean h]) (by rw [e]; rfl) (.int (signed32 (-i-1)))

theorem widthRep {a : Ty} (x : E (.seq a)) (ok : x.val.ok = true) :
    Fits (F.length_1 x) := by
  unfold Fits
  rw [lengthInt x ok]
  exact .int _

theorem sizeRep (x : E .t_string) (h : Fits x) :
    Fits (F.String_length_1 x) := by
  obtain ⟨u,e⟩ := shapeString x h
  exact represented (k:="String.length") (xs:=[x.val]) r72
    (by simp [Rep.clean h]) (by rw [e]; rfl) (.int u.length)

theorem joinRep (x y : E .t_string) (h : Fits x) (g : Fits y) :
    Fits (F.alt3 x y) := by
  obtain ⟨u,e⟩ := shapeString x h
  obtain ⟨v,f⟩ := shapeString y g
  exact represented (k:="++") (xs:=[x.val,y.val]) r41
    (by simp [Rep.clean h,Rep.clean g]) (by rw [e,f]; rfl) (stringRep (u ++ v))

theorem primBool (x : E .t_bool) (h : Fits x) : Fits (F.prim_bool_1 x) := by
  obtain ⟨b,e⟩ := shapeBool x h
  exact represented (k:="prim_bool") (xs:=[x.val]) r437
    (by simp [Rep.clean h]) (by rw [e]; rfl) (primRep (.flag b))

theorem primNumber (x : E .t_number) (h : Fits x) : Fits (F.prim_number_1 x) := by
  obtain ⟨n,e⟩ := shapeNumber x h
  exact represented (k:="prim_number") (xs:=[x.val]) r439
    (by simp [Rep.clean h]) (by rw [e]; rfl) (primRep (.number n))

theorem primText (x : E .t_string) (h : Fits x) : Fits (F.prim_string_1 x) := by
  obtain ⟨s,e⟩ := shapeString x h
  exact represented (k:="prim_string") (xs:=[x.val]) r440
    (by simp [Rep.clean h]) (by rw [e]; rfl) (primRep (.text s))

theorem primValue (x : E .t_prim) (h : Fits x) : Fits (F.value_prim_1 x) := by
  obtain ⟨d,e⟩ := shapePrim x h
  exact represented (k:="value_prim") (xs:=[x.val]) r1016
    (by simp [Rep.clean h]) (by rw [e]; rfl) (.value (.primitive d))

theorem locValue (x : E .t_object_loc) (h : Fits x) : Fits (F.value_object_1 x) := by
  obtain ⟨i,e⟩ := (show ∃ i, x.val = loc i from Rep.form h)
  exact represented (k:="value_object") (xs:=[x.val]) r1015
    (by simp [Rep.clean h]) (by rw [e]; rfl) (.value (.object i))

theorem dataIntro (v : E .t_value) (w e c : E .t_bool) (h : Fits v)
    (hw : w.val.ok = true) (he : e.val.ok = true) (hc : c.val.ok = true) :
    Fits (F.attributes_data_intro_4 v w e c) := by
  obtain ⟨a,eq⟩ := shapeValue v h
  exact represented (k:="attributes_data_intro") (xs:=[v.val,w.val,e.val,c.val]) r97
    (by simp [Rep.clean h, hw, he, hc]) (by rw [eq]; rfl)
    (dataRep a (w.val == yes) (e.val == yes) (c.val == yes))

theorem dataFresh (v : E .t_value) (h : Fits v) :
    Fits (F.attributes_data_intro_all_true_1 v) := by
  obtain ⟨a,eq⟩ := shapeValue v h
  exact represented (k:="attributes_data_intro_all_true") (xs:=[v.val]) r98
    (by simp [Rep.clean h]) (by rw [eq]; rfl) (dataRep a true true true)

theorem dataConstant (v : E .t_value) (h : Fits v) :
    Fits (F.attributes_data_intro_constant_1 v) := by
  obtain ⟨a,eq⟩ := shapeValue v h
  exact represented (k:="attributes_data_intro_constant") (xs:=[v.val]) r99
    (by simp [Rep.clean h]) (by rw [eq]; rfl) (dataRep a false false false)

theorem dataField (x : E .t_attributes_data) (h : Fits x) :
    Fits (F.attributes_data_of_1 x) := by
  obtain ⟨a,w,e,c,eq⟩ := shapeData x h
  exact represented (k:="attributes_data_of") (xs:=[x.val]) r100
    (by simp [Rep.clean h]) (by rw [eq]; rfl) (.attr (.data a w e c))

theorem accessorField (x : E .t_attributes_accessor) (h : Fits x) :
    Fits (F.attributes_accessor_of_1 x) := by
  obtain ⟨g,s,e,c,eq⟩ := shapeAccess x h
  exact represented (k:="attributes_accessor_of") (xs:=[x.val]) r89
    (by simp [Rep.clean h]) (by rw [eq]; rfl) (.attr (.accessor g s e c))

theorem strictField (v : E .t_value)
    (first : v = F.value_object_1 F.prealloc_throw_type_error_0) :
    Fits (F.attributes_accessor_of_1 (F.attributes_accessor_intro_4 v v F.false_0 F.false_0)) := by
  unfold Fits
  rw [(strict_accessor_bound v _ first rfl).2]
  exact .attr _

theorem description (x : E .t_attributes) (h : Fits x) :
    Fits (F.descriptor_of_attributes_1 x) := by
  obtain ⟨a,eq⟩ := shapeAttr x h
  exact represented (k:="descriptor_of_attributes") (xs:=[x.val]) r166
    (by simp [Rep.clean h]) (by rw [eq]; rfl) (descriptorRep (.full a))

theorem objectRep {o : T} (h : IsObj o) : Rep .t_object o := by
  apply rep_iff.mpr
  refine ⟨h.clean,?_⟩
  obtain ⟨a,c,m,rfl,_⟩ := h
  refine ⟨⟨a,c,m,rfl⟩, ?_⟩
  intro _ _ e
  have tag : route "object" 3 ≠ some ("object", 3, "node") := by decide +kernel
  cases e with
  | operand _ _ hit => exact False.elim (tag hit)

theorem newRep (p : E .t_value) (c : E .t_string) (hp : p.val.ok = true) (hc : c.val.ok = true) :
    Fits (F.object_new_2 p c) :=
  objectRep (freshObject p c hp hc)

theorem ownGetterRep (x : E .t_object) (v : E .t_builtin_get_own_prop) (h : Fits x)
    (ok : v.val.ok = true) : Fits (F.object_with_get_own_property_2 x v) :=
  objectRep (getterObject x v (shapeObj x h) ok)

theorem getRep (x : E .t_object) (v : E .t_builtin_get) (h : Fits x)
    (ok : v.val.ok = true) : Fits (F.object_with_get_2 x v) :=
  represented (k:="object_with_get") (xs:=[x.val,v.val]) r369
    (by simp [Rep.clean h,ok]) rfl (objectRep ((shapeObj x h).slotSet "object_get_" ok))

theorem prototypeRep (x : E .t_object) (v : E .t_value) (h : Fits x)
    (ok : v.val.ok = true) : Fits (F.object_set_proto_2 x v) :=
  represented (k:="object_set_proto") (xs:=[x.val,v.val]) r365 (by simp [Rep.clean h,ok]) rfl
    (objectRep ((shapeObj x h).modified fun a =>
      {a with prototype := if v.val == nullV then none else v.val.acc?.join}))

theorem extensibleRep (x : E .t_object) (v : E .t_bool) (h : Fits x)
    (ok : v.val.ok = true) : Fits (F.object_set_extensible_2 x v) :=
  represented (k:="object_set_extensible") (xs:=[x.val,v.val]) r363
    (by simp [Rep.clean h,ok]) rfl
    (objectRep ((shapeObj x h).modified fun a => {a with extensible := v.val == yes}))

theorem classRep (x : E .t_object) (v : E .t_string) (h : Fits x) (ok : v.val.ok = true) :
    Fits (F.object_set_class_2 x v) := by
  obtain ⟨o,_,s,eq,_,clean⟩ := shapeObj x h
  exact represented (k:="object_set_class") (xs:=[x.val,v.val]) r362
    (by simp [Rep.clean h,ok]) (by rw [eq]; rfl)
    (objectRep (o := .node "object" [.obj o,v.val,s]) ⟨o,_,s,rfl,ok,clean⟩)

theorem invokableRep (x : E .t_object) (c : E (.opt .t_construct))
    (f : E (.opt .t_call)) (b : E (.opt .t_builtin_has_instance)) (h : Fits x)
    (hc : c.val.ok = true) (hf : f.val.ok = true) (hb : b.val.ok = true) :
    Fits (F.object_with_invokation_4 x c f b) :=
  represented (k:="object_with_invokation") (xs:=[x.val,c.val,f.val,b.val]) r371
    (by simp [Rep.clean h,hc,hf,hb]) rfl (objectRep ((shapeObj x h).slots
      [("object_construct_",c.val),("object_call_",f.val),("object_has_instance_",b.val)]
      (by simp [hc,hf,hb])))

theorem detailsRep (x : E .t_object) (s : E (.opt (.seq .t_env_loc))) (p : E (.opt (.seq .t_string)))
    (c : E (.opt .t_funcbody)) (t : E (.opt .t_object_loc)) (b : E (.opt .t_value))
    (a : E (.opt (.seq .t_value))) (m : E (.opt .t_object_loc)) (h : Fits x)
    (hs : s.val.ok = true) (hp : p.val.ok = true) (hc : c.val.ok = true)
    (ht : t.val.ok = true) (hb : b.val.ok = true) (ha : a.val.ok = true) (hm : m.val.ok = true) :
    Fits (F.object_with_details_8 x s p c t b a m) :=
  represented (k:="object_with_details") (xs:=[x.val,s.val,p.val,c.val,t.val,b.val,a.val,m.val])
    r367 (by simp [Rep.clean h,hs,hp,hc,ht,hb,ha,hm]) rfl (objectRep ((shapeObj x h).slots
      [("object_scope_",s.val),("object_formal_parameters_",p.val),("object_code_",c.val),
       ("object_target_function_",t.val),("object_bound_this_",b.val),
       ("object_bound_args_",a.val),("object_parameter_map_",m.val)]
      (by simp [hs,hp,hc,ht,hb,ha,hm])))

end JsProof.JSCert.Typed.Total.Site
