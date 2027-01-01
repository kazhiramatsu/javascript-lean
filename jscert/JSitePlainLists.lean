import JSitePlainScalars

/-!
Reading a list backwards needs proof that the tail has the list layout.
A primitive with an empty args projection cannot stand for an empty tail.
This includes lists of lexical environments and optional expressions.
-/
namespace JsProof.JSCert.Typed.NoSymbols
open Concrete Total
set_option maxRecDepth 18000
set_option maxHeartbeats 4500000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem fromParts {a : Ty} (x : E (.seq a)) (tracked : Stored.tracked a = true)
    (ok : x.val.ok = true) (h : FreeList x.val.args) : Free x.val := by
  obtain ⟨xs,eq⟩ := (Stored.typed x.property).1 tracked ok
  rw [eq] at h ⊢
  exact node h

theorem expose_sym47 {a : Ty} (x : E a) (y : E (.seq a)) (tracked : Stored.tracked a = true)
    (ok : (F.sym47 x y).val.ok = true) (h : Free (F.sym47 x y).val) :
    FreeList [x.val,y.val] := by
  have hy := Site.first (Site.rest (Site.inputs "::" [x.val,y.val] ok))
  have raw : Free (ls (x.val :: y.val.args)) :=
    resultOf (xs:=[x.val,y.val]) (k:="::") r47 rfl ok h
  have good : FreeList (x.val :: y.val.args) := raw.parts
  exact ⟨good.1,fromParts y tracked hy good.2,trivial⟩

theorem exposedJoin {xs ys : List T} (h : Free (ls (xs ++ ys))) :
    FreeList xs ∧ FreeList ys := by
  have parts : FreeList (xs ++ ys) := h.parts
  exact ⟨FreeList.each (fun _ e => parts.item (List.mem_append.mpr (.inl e))),
    FreeList.each (fun _ e => parts.item (List.mem_append.mpr (.inr e)))⟩

theorem expose_sym38 {a : Ty} (x : E (.seq a)) (y : E a) (tracked : Stored.tracked a = true)
    (ok : (F.sym38 x y).val.ok = true) (h : Free (F.sym38 x y).val) :
    FreeList [x.val,y.val] := by
  have hx := Site.first (Site.inputs "&" [x.val,y.val] ok)
  have result : Free (ls (x.val.args ++ [y.val])) :=
    resultOf (xs:=[x.val,y.val]) (k:="&") r38 rfl ok h
  have pair := exposedJoin result
  exact ⟨fromParts x tracked hx pair.1,pair.2.1,trivial⟩

theorem appendView {k : String} {a : Ty} (x y : E (.seq a)) (tracked : Stored.tracked a = true)
    (routeOk : route k 2 = some (k,2,"compute"))
    (eval : ∀ xs ys, compute {} k [ls xs,ls ys] = some (ls (xs ++ ys)))
    (ok : (op {} k [x.val,y.val]).ok = true) :
    Free (op {} k [x.val,y.val]) ↔ FreeList [x.val,y.val] := by
  have both := Site.inputs k [x.val,y.val] ok
  obtain ⟨xs,left⟩ := (Stored.typed x.property).1 tracked (Site.first both)
  obtain ⟨ys,right⟩ := (Stored.typed y.property).1 tracked (Site.first (Site.rest both))
  rw [left,right] at both ⊢
  rw [Invariant.compute_eq routeOk both (eval xs ys)]
  exact ⟨fun p => ⟨node (exposedJoin p).1,node (exposedJoin p).2,trivial⟩,
    fun p => node (FreeList.join (xs:=xs) (ys:=ys) p.1.parts p.2.1.parts)⟩

theorem expose_LibList_append_2 {a : Ty} (x y : E (.seq a)) (tracked : Stored.tracked a = true)
    (ok : (F.LibList_append_2 x y).val.ok = true) (p : Free (F.LibList_append_2 x y).val) :
    FreeList [x.val,y.val] :=
  (appendView x y tracked (k:="LibList.append") r67 (fun _ _ => rfl) ok).mp p

theorem expose_sym41 {a : Ty} (x y : E (.seq a)) (tracked : Stored.tracked a = true)
    (ok : (F.sym41 x y).val.ok = true) (p : Free (F.sym41 x y).val) :
    FreeList [x.val,y.val] :=
  (appendView x y tracked (k:="++") r41 (fun _ _ => rfl) ok).mp p

theorem make_LibList_append_2 {a : Ty} (x y : E (.seq a)) (tracked : Stored.tracked a = true)
    (ok : (F.LibList_append_2 x y).val.ok = true) (p : Free x.val) (q : Free y.val) :
    Free (F.LibList_append_2 x y).val :=
  (appendView x y tracked (k:="LibList.append") r67 (fun _ _ => rfl) ok).mpr ⟨p,q,trivial⟩

theorem formalBindingFree (xs : E (.seq .t_value)) (head : E .t_value)
    (tail : E (.seq .t_value)) (ok : xs.val.ok = true)
    (split : (xs = F.nil_0 ∧ head = F.undef_0 ∧ tail = F.nil_0) ∨ xs = F.sym47 head tail)
    (p : Free xs.val) : Free head.val ∧ Free tail.val := by
  rcases split with ⟨_,h,t⟩|cons
  · rw [h,t]
    have val := Site.undefValue
    change (show E .t_value from F.undef_0).val = _ at val
    rw [val]
    exact ⟨trivial,trivial⟩
  · rw [cons] at ok p
    have both := expose_sym47 head tail rfl ok p
    exact ⟨both.1,both.2.1⟩

end JsProof.JSCert.Typed.NoSymbols
