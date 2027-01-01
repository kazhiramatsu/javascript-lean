import JPreservationCertified

/-!
Concrete witnesses for the existing typed judgments. Merely knowing
that a raw tree is clean would not supply any of these typing proofs.
-/
namespace JsProof.JSCert.Typed.Invariant
open Concrete Total Total.Heap Window
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

variable {s x r : T}

theorem has_op {ts t k xs v} (sign : Signature k ts t) (args : Args ts xs)
    (produces : op {} k xs = v) : Has t v :=
  produces ▸ Has.apply sign args

theorem flag_typed (b : Bool) : Has .t_bool (flag b) := by
  cases b with
  | false => exact has_op (.group3 .false_0) .nil (compute_eq r286 rfl rfl)
  | true => exact has_op (.group3 .true_0) .nil (compute_eq r996 rfl rfl)

theorem Name.typed (h : Name x) : Has .t_string x := by
  obtain ⟨u,rfl,hu⟩ := h
  exact .utf16 u hu.1

theorem Label.typed (h : Label x) : Has .t_label x := by
  rcases h with rfl | ⟨n,rfl,name⟩
  · exact .nullary
  · exact has_op (.group13 .label_string_1) (.cons name.typed .nil)
      (node_eq r303 (single_ok name.clean))

theorem Window.Literal.typed {l v} (h : Literal l v) : Has .t_literal l := by
  cases h with
  | boolean b => exact .astBool b
  | null => exact .astNull
  | number n => exact .astNumber (.number n)
  | text u hu =>
    exact has_op (.group13 .literal_string_1) (.cons (.utf16 u hu.1) .nil)
      (node_eq r308 (single_ok (Primitive.clean (.string u hu))))

theorem Primitive.typed (h : Primitive x) : Has .t_prim x := by
  have ok := single_ok h.clean
  cases h with
  | undef => exact has_op (.group15 .prim_undef_0) .nil (compute_eq r441 rfl rfl)
  | null => exact has_op (.group15 .prim_null_0) .nil (compute_eq r438 rfl rfl)
  | boolean b =>
    exact has_op (.group15 .prim_bool_1) (.cons (flag_typed b) .nil) (compute_eq r437 ok rfl)
  | number n =>
    exact has_op (.group15 .prim_number_1) (.cons (.number n) .nil) (compute_eq r439 ok rfl)
  | string u hu =>
    exact has_op (.group15 .prim_string_1) (.cons (.utf16 u hu.1) .nil) (compute_eq r440 ok rfl)

theorem Value.typed (h : Value s x) : Has .t_value x := by
  have ok := single_ok h.clean
  have val := Value_asVal h
  cases h with
  | primitive p =>
    refine has_op (.group31 .value_prim_1) (.cons p.typed .nil) ?_
    exact (compute_eq (v := asVal x) r1016 ok rfl).trans val
  | @object i _ =>
    exact has_op (.group31 .value_object_1) (.cons (.objectId i) .nil) (compute_eq r1015 ok rfl)

theorem three_ok {x y z : T} (a : x.ok = true) (b : y.ok = true) (c : z.ok = true) :
    [x,y,z].all T.ok = true := by simp [a,b,c]

theorem Reference.typed (h : Reference s x) (hs : StateOK s) : Has .t_ref x := by
  cases h with
  | @env l k b live key =>
    have env : Has .t_env_loc l := by
      obtain ⟨_,alloc⟩ := hs.allocation
      obtain ⟨i,_,rfl⟩ := alloc.envKeys _ live
      exact .envId i
    exact has_op (.group5 .ref_create_env_loc_3)
      (.cons env (.cons key.typed (.cons (flag_typed b) .nil)))
      (compute_eq r456 (three_ok (hs.env_clean live) key.clean (Primitive.clean (.boolean b))) rfl)
  | @property v k b value _ key =>
    exact has_op (.group5 .ref_create_value_3)
      (.cons value.typed (.cons key.typed (.cons (flag_typed b) .nil)))
      (compute_eq r457 (three_ok value.clean key.clean (Primitive.clean (.boolean b))) rfl)

theorem Normal.typed (h : Normal s x) (hs : StateOK s) : Has .t_resvalue x := by
  cases h with
  | empty => exact has_op (.group15 .resvalue_empty_0) .nil (node_eq r482 rfl)
  | value val =>
    refine has_op (.group15 .resvalue_value_1) (.cons val.typed .nil) ?_
    exact (compute_eq (v := asVal x) r485 (single_ok val.clean) rfl).trans (Value_asVal val)
  | reference ref =>
    apply has_op (.group15 .resvalue_ref_1) (.cons (ref.typed hs) .nil)
    apply compute_eq r484 (single_ok (ref.clean hs))
    cases ref <;> rfl

private theorem labeled {kind : String} {l}
    (ht : Has .t_restype (atom ("restype_" ++ kind))) (hs : StateOK s)
    (value : x = emptyRV ∨ Value s x) (label : Label l) :
    Has .t_res (result kind x l) := by
  have n : Normal s x := value.elim (fun e => e.symm ▸ Normal.empty) Normal.value
  exact has_op (.group5 .res_intro_3)
    (.cons ht (.cons (n.typed hs) (.cons label.typed .nil)))
    (compute_eq r470 (three_ok (by simp [atom,T.ok]) (n.clean hs) label.clean) rfl)

theorem Result.typed (h : Result s r) (hs : StateOK s) : Has .t_res r := by
  cases h with
  | normal n =>
    exact has_op (.group6 .res_normal_1) (.cons (n.typed hs) .nil)
      (compute_eq r472 (single_ok (n.clean hs)) rfl)
  | returned v =>
    exact has_op (.group6 .res_return_1) (.cons ((Normal.value v).typed hs) .nil)
      (compute_eq r474 (single_ok v.clean) rfl)
  | raised v =>
    exact has_op (.group6 .res_throw_1) (.cons ((Normal.value v).typed hs) .nil)
      (compute_eq r475 (single_ok v.clean) rfl)
  | stopped v l =>
    exact labeled (has_op (.group15 .restype_break_0) .nil (node_eq r478 rfl)) hs v l
  | continued v l =>
    exact labeled (has_op (.group15 .restype_continue_0) .nil (node_eq r479 rfl)) hs v l

end JsProof.JSCert.Typed.Invariant
