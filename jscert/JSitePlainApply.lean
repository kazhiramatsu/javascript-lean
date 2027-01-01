import JSitePlainOps

/-! Allocation and unary calls transfer only previously available data.
The result of allocating a fresh object is a location and an updated store. -/
namespace JsProof.JSCert.Typed.NoSymbols
open Concrete Objects Total
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem expose_res_intro_3 (x : E .t_restype) (y : E .t_resvalue) (z : E .t_label)
    (ok : (F.res_intro_3 x y z).val.ok = true) (p : Free (F.res_intro_3 x y z).val) :
    FreeList [x.val,y.val,z.val] := by
  have q := resultOf (k:="res_intro") (xs:=[x.val,y.val,z.val])
    (y:=.node "res" [x.val,asVal y.val,z.val]) r470 rfl ok p
  rw [Free] at q
  exact ⟨q.1, original q.2.1, q.2.2⟩

theorem make_object_alloc_2 (s : E .t_state) (obj : E .t_object)
    (ok : (F.object_alloc_2 s obj).val.ok = true) (state : Free s.val) (content : Free obj.val) :
    Free (F.object_alloc_2 s obj).val := by
  have hs := Site.first (Site.inputs "object_alloc" [s.val,obj.val] ok)
  obtain ⟨_,_,i,eq,_,_⟩ := Stored.Frame.isLive (Stored.typed s.property) hs
  let l := loc (i.toNat+65536)
  have key : Free l := by trivial
  have inc := state.change 2 (show Free (.z (i+1)) from trivial)
  exact produced (k:="object_alloc") (xs:=[s.val,obj.val])
    (y:=pair l (store (s.val.replaceAt 2 (.z (i+1))) l obj.val))
    r323 (by rw [eq]; rfl) (key.both (inc.store key content))

theorem applyFree {f : T} (x : E .t_value)
    (names : f.ok = true → ∃ k, f = atom k ∧ k ∈ unaryFns)
    (ok : (op {} "apply" [f,x.val]).ok = true) (h : Free x.val) :
    Free (op {} "apply" [f,x.val]) := by
  obtain ⟨k,eq,hk⟩ := names (Site.first (Site.inputs _ _ ok))
  obtain ⟨v,ex⟩ := Stored.typed x.property (Site.first (Site.rest (Site.inputs _ _ ok)))
  rw [ex] at h
  rw [eq,ex]
  let xs := if k == "spec_to_primitive_auto" then [.val v,absent] else [T.val v]
  let y := T.node (if k == "spec_to_primitive_auto" then "spec_to_primitive" else k) xs
  have fields : FreeList xs := by
    unfold xs
    split
    · exact ⟨h,trivial,trivial⟩
    · exact ⟨h,trivial⟩
  apply produced (k:="apply") (xs:=[atom k,.val v]) (y:=y) r82 _ (node fields)
  unfold y xs
  simp [unaryFns] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;> cases v
  all_goals first | rfl | cases ‹Values.Datum› <;> rfl

theorem make_alt0 (f : E .t_conv) (x : E .t_value)
    (ok : (F.alt0 f x).val.ok = true) (h : Free x.val) : Free (F.alt0 f x).val :=
  applyFree (f:=f.val) x (Stored.typed f.property) ok h

theorem make_alt1 (f : E .t_specfn) (x : E .t_value)
    (ok : (F.alt1 f x).val.ok = true) (h : Free x.val) : Free (F.alt1 f x).val :=
  applyFree (f:=f.val) x (Stored.typed f.property) ok h

end JsProof.JSCert.Typed.NoSymbols
