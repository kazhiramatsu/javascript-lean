import JSitePlainWrite

/-! Scalar sorts whose witnesses cannot carry symbols. A string list is
checked element by element, not by looking at the list tag alone. -/
namespace JsProof.JSCert.Typed.NoSymbols
open Concrete Objects Total
set_option maxRecDepth 18000
set_option maxHeartbeats 3900000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem moved {a : Ty} {x y : E a} (eq : x = y) (h : Free y.val) : Free x.val := eq.symm ▸ h

theorem eitherFree {a : Ty} (p : Prop) (x y : E a) (hx : Free x.val) (hy : Free y.val) :
    Free (choose p x y).val := by
  unfold choose
  split <;> assumption

theorem bounded_bool (x : E .t_bool) (ok : x.val.ok = true) : Free x.val := by
  obtain ⟨_,eq⟩ := Stored.typed x.property ok
  rw [eq]
  trivial

theorem bounded_int (x : E .t_int) (ok : x.val.ok = true) : Free x.val := by
  obtain ⟨_,eq⟩ := Stored.typed x.property ok
  rw [eq]
  trivial

theorem bounded_number (x : E .t_number) (ok : x.val.ok = true) : Free x.val := by
  obtain ⟨_,eq⟩ := Stored.typed x.property ok
  rw [eq]
  trivial

theorem bounded_object_loc (x : E .t_object_loc) (ok : x.val.ok = true) : Free x.val := by
  obtain ⟨_,eq⟩ := Stored.typed x.property ok
  rw [eq]
  trivial

theorem bounded_prealloc (x : E .t_prealloc) (ok : x.val.ok = true) : Free x.val := by
  obtain ⟨_,eq⟩ := Stored.typed x.property ok
  rw [eq]
  trivial

theorem bounded_string (x : E .t_string) (ok : x.val.ok = true) : Free x.val := by
  obtain ⟨_,eq⟩ := Stored.typed x.property ok
  rw [eq]
  trivial

theorem bounded_prim (x : E .t_prim) (ok : x.val.ok = true) : Free x.val := by
  obtain ⟨_,eq⟩ := Stored.typed x.property ok
  rw [eq]
  trivial

theorem bounded_attributes_accessor (x : E .t_attributes_accessor)
    (ok : x.val.ok = true) : Free x.val := by
  obtain ⟨_,_,_,_,eq⟩ := Stored.typed x.property ok
  rw [eq]
  trivial

theorem bounded_native_error (x : E .t_native_error) (ok : x.val.ok = true) : Free x.val := by
  obtain ⟨_,eq,_⟩ := Stored.typed x.property ok
  rw [eq]
  trivial

theorem bounded_preftype (x : E .t_preftype) (ok : x.val.ok = true) : Free x.val := by
  rcases Stored.typed x.property ok with eq | eq <;> rw [eq] <;> trivial

theorem bounded_math (x : E .t_math) (ok : x.val.ok = true) : Free x.val := by
  rw [(Stored.typed x.property ok).2]
  trivial

theorem bounded_bits (x : E .t_bits) (ok : x.val.ok = true) : Free x.val := by
  rw [(Stored.typed x.property ok).2]
  trivial

theorem bounded_strings (x : E (.seq .t_string)) (ok : x.val.ok = true) : Free x.val := by
  obtain ⟨fields,names⟩ := Stored.typed x.property
  obtain ⟨xs,eq⟩ := fields rfl ok
  rw [eq] at ok names ⊢
  apply node
  apply FreeList.each
  intro t mem
  obtain ⟨_,textEq⟩ := names t mem (List.all_eq_true.mp
      (show xs.all T.ok = true from by simpa [ls,T.ok] using ok) t mem)
  rw [textEq]
  trivial

theorem Free.orElseV {x d : T} (h : Free x) (g : Free d) : Free (T.orElseV x d) := by
  unfold T.orElseV
  split
  · exact g
  · exact h.part 0

theorem Free.outAt {x : T} (h : Free x) : Free (Concrete.outAt x) := by
  unfold Concrete.outAt
  split
  · trivial
  · split
    · exact (h.part _).wrap
    · dsimp only; split
      · exact ((h.part _).part _).wrap
      · trivial

theorem Free.overwrite {x r : T} (h : Free x) (g : Free r) :
    Free (if r.atN 1 == emptyRV then r.replaceAt 1 x else r) := by
  split
  · exact g.change 1 h
  · exact g

theorem Free.writeDecl {s l k m v : T} (hs : Free s) (hl : Free l)
    (hk : Free k) (hm : Free m) (hv : Free v) :
    Free (let e := getKey (s.atN 1) l
          if e.tag == "env_record_decl" then Concrete.envWrite s l (envDecl (putKey (e.atN 0) k (pair m v))) else s) := by
  dsimp only
  split
  · exact hs.envWrite hl (node ⟨(((hs.part 1).read l (d:=absent) trivial).part 0).put hk
      (hm.both hv),trivial⟩)
  · exact hs

end JsProof.JSCert.Typed.NoSymbols
