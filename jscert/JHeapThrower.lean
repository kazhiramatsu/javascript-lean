import JHeapKeys
namespace JsProof.JSCert.Typed.Total.Heap
open Concrete Objects Values
set_option maxHeartbeats 500000
set_option maxRecDepth 16000
set_option backward.match.sparseCases false

theorem keyed_builtin (p c : T) (xs : List (String × T × Bool))
    (hx : xs.all (fun t => t.2.1.value?.isSome) = true) : Keyed (builtin p c xs) := by
  unfold builtin
  have base : Keyed (newObject p c) := ⟨_,c,nilV,rfl,List.nodup_nil⟩
  generalize newObject p c = obj at base ⊢
  induction xs generalizing obj with
  | nil => exact base
  | cons x xs ih =>
    rcases x with ⟨k,v,b⟩
    simp only [List.all_cons,Bool.and_eq_true] at hx
    obtain ⟨hv,ht⟩ := hx
    cases v <;> simp only [T.value?,Option.isSome_none,Bool.false_eq_true] at hv
    apply ih ht
    obtain ⟨a,c,m,rfl,u⟩ := base
    exact ⟨_,c,m,rfl,u⟩

private def strictBuiltin (l obj : T) :=
  modify (setSlot (setSlot (nativeFn l false obj) "object_scope_" (present rootLex))
    "object_formal_parameters_" (present nilV))
    (fun a => {a with extensible := false})

private theorem strictBuiltin_call (l x : T) (hx : Keyed x) :
    slot (strictBuiltin l x) "object_call_" = present (.node "call_prealloc" [l]) := by
  obtain ⟨h1,r1⟩ := hx.native_call l false
  obtain ⟨h2,r2⟩ := h1.keep_call "object_scope_" (present rootLex) (by decide)
  obtain ⟨h3,r3⟩ := h2.keep_call "object_formal_parameters_" (present nilV) (by decide)
  exact (h3.modify_call (fun a => {a with extensible := false})).trans (r3.trans (r2.trans r1))

private def throwerBase :=
  builtin (pre "prealloc_function_proto") (text "Function") [("length",num (.ofNat 0),false)]

private theorem thrower_at_head :
    getObj initial (loc 73) =
      modify (setSlots (nativeFn (pre "prealloc_throw_type_error") false throwerBase)
        [("object_scope_",present rootLex),("object_formal_parameters_",present nilV)])
        (fun a => {a with extensible := false}) := by rfl

private theorem thrower_layout : getObj initial (loc 73) =
    strictBuiltin (pre "prealloc_throw_type_error") throwerBase := by
  rw [thrower_at_head]
  unfold strictBuiltin setSlots
  simp only [List.foldl_cons,List.foldl_nil]

theorem initial_thrower_call :
    callSlot initial (loc 73) = present (.node "call_prealloc" [loc 73]) := by
  have base : Keyed throwerBase := keyed_builtin _ _ _ (by decide +kernel)
  rw [callSlot,ite_eq_left (by decide +kernel),thrower_layout,strictBuiltin_call _ _ base]
  rfl

end JsProof.JSCert.Typed.Total.Heap
