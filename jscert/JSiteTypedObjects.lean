import JSiteTypedNumbers

/-!
Argument collection for operations with varying arity. The induction
records the original argument order. The clean branch supplies both type
shape and separate cleanliness of each operand. Operations on an input
fault follow the rejecting branch of op.
-/
namespace JsProof.JSCert.Typed.Stored
open Concrete Total Objects
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
set_option Elab.async false
set_option backward.match.sparseCases false

def Collect (P : List T → Prop) (seen : List T) : List Ty → Prop
  | [] => P seen
  | t :: ts => ∀ x, Stable t x → x.ok = true → Collect P (seen ++ [x]) ts

theorem Many.width {xs ts} (args : Many ts xs) : xs.length = ts.length := by
  induction args with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Many.collect {P : List T → Prop} {ts xs} (args : Many ts xs) (ok : xs.all T.ok = true)
    (seen : List T) (h : Collect P seen ts) : P (seen ++ xs) := by
  induction args generalizing seen with
  | nil => rw [List.append_nil]; exact h
  | cons h₁ _ ih =>
    have next := ih (Site.rest ok) (seen ++ [_]) (h _ h₁ (Site.first ok))
    rwa [List.append_assoc,List.singleton_append] at next

theorem assembled {k t ts} (r : route k (List.length ts) = some (k,List.length ts,"compute"))
    (h : Collect (fun xs => Stable t ((compute {} k xs).getD (.fault k))) [] ts) :
    Produces k ts t := by
  intro xs args
  rw [←args.width] at r
  apply computed r
  intro ok
  exact args.collect ok [] h

/-- Keep the concrete fold opaque while checking the slot invariant. -/
theorem pickedRecord {v : T} {k : String} {xs : List T} (ok : IsObj v)
    (eq : compute {} k xs = some v) : Record ((compute {} k xs).getD (.fault k)) := by
  rw [eq]
  exact record_of_object ok

theorem objectArgs : Produces "object_for_args_object"
    [.t_object,.t_object_loc,.t_builtin_get,.t_builtin_get_own_prop,
     .t_builtin_define_own_prop,.t_builtin_delete] .t_object := by
  apply assembled r339
  intro o layout ho m _ hm g _ hg h _ hh d _ hd r _ hr _
  refine pickedRecord (((layout ho).valid ho).slots
    [("object_parameter_map_",present m),("object_get_",g),("object_get_own_prop_",h),
     ("object_define_own_prop_",d),("object_delete_",r)] (by simp [present,T.ok,hm,hg,hh,hd,hr])) ?_
  rfl

theorem objectCalls : Produces "object_with_invokation"
    [.t_object,.opt .t_construct,.opt .t_call,.opt .t_builtin_has_instance] .t_object := by
  apply assembled r371
  intro o layout ho c _ hc f _ hf b _ hb _
  refine pickedRecord (((layout ho).valid ho).slots
    [("object_construct_",c),("object_call_",f),("object_has_instance_",b)]
    (by simp [hc,hf,hb])) ?_
  rfl

theorem objectDetails : Produces "object_with_details"
    [.t_object,.opt (.seq .t_env_loc),.opt (.seq .t_string),.opt .t_funcbody,
     .opt .t_object_loc,.opt .t_value,.opt (.seq .t_value),.opt .t_object_loc] .t_object := by
  apply assembled r367
  intro o layout ho s _ hs p _ hp c _ hc t _ ht b _ hb a _ ha m _ hm _
  refine pickedRecord (((layout ho).valid ho).slots
    [("object_scope_",s),("object_formal_parameters_",p),("object_code_",c),
     ("object_target_function_",t),("object_bound_this_",b),("object_bound_args_",a),
     ("object_parameter_map_",m)] (by simp [hs,hp,hc,ht,hb,ha,hm])) ?_
  rfl

theorem objectNew : Produces "object_new" [.t_value,.t_string] .t_object :=
  binary (s:=.t_object) r350 fun p _ _ _ _ hc _ => record_of_object (newOK p hc)

theorem objectClass : Produces "object_set_class" [.t_object,.t_string] .t_object := by
  apply binary r362
  intro o c layout _ ho _ _
  obtain ⟨a,_,m,rfl⟩ := layout ho
  exact ⟨a,c,m,rfl⟩

theorem objectPrototype : Produces "object_set_proto" [.t_object,.t_value] .t_object := by
  apply binary r365
  intro o p layout _ ho _ _
  exact record_of_object (((layout ho).valid ho).modified fun a =>
    {a with prototype := if p == nullV then none else p.acc?.join})

theorem objectFlag {k : String} (r : route k 2 = some (k,2,"compute"))
    (step : ∀ o b, compute {} k [o,b] =
      some (modify o fun a => {a with extensible := b == yes})) :
    Produces k [.t_object,.t_bool] .t_object := by
  apply binary r
  intro o b layout _ ho _ _
  rw [step]
  exact record_of_object (((layout ho).valid ho).modified fun a => {a with extensible := b == yes})

theorem objectSlot {k : String} {a} (r : route k 2 = some (k,2,"compute"))
    (key : String) (step : ∀ o v, compute {} k [o,v] = some (setSlot o key v)) :
    Produces k [.t_object,a] .t_object := by
  apply binary r
  intro o v layout _ ho hv _
  rw [step]
  exact record_of_object (((layout ho).valid ho).slotSet key hv)

theorem objectPrimitive : Produces "object_with_primitive_value" [.t_object,.t_value] .t_object := by
  apply binary r372
  intro o v layout _ ho hv _
  exact record_of_object (((layout ho).valid ho).slotSet "object_prim_value_"
    (show (present v).ok = true by simp [T.ok,present,hv]))

end JsProof.JSCert.Typed.Stored
