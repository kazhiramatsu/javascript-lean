import JPreservationShape

/-!
Propagation across the polymorphic operations. A sequence of tracked
type has a list spine on every clean branch, so the overloaded ++ must
take its list branch and cannot perform string concatenation.
-/
namespace JsProof.JSCert.Typed.Invariant.Shape
open Concrete Total Window
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

variable {a b : Ty} {x y : T} {xs ys : List T}

theorem both {x y : T} (h : [x,y].all T.ok = true) : x.ok = true ∧ y.ok = true := by
  simpa using h

theorem contents (h : ∀ z ∈ xs, Valid a z) : Valid (.seq a) (ls xs) :=
  ⟨h, fun _ _ => rfl⟩

theorem combine (left : Valid (.seq a) x) (right : Valid (.seq a) y) :
    Valid (.seq a) (ls (x.args ++ y.args)) := by
  apply contents
  intro z mem
  rcases List.mem_append.mp mem with inl | inr
  · exact left.1 z inl
  · exact right.1 z inr

theorem list_append (live : needed (.seq a) = true)
    (left : Valid (.seq a) x) (right : Valid (.seq a) y) :
    Valid (.seq a) (op {} "++" [x,y]) := by
  apply construct
  intro ok
  have ev : compute {} "++" [x,y] = some (ls (x.args ++ y.args)) := by
    rw [left.2 live (both ok).1,right.2 live (both ok).2]
    rfl
  rw [compute_eq r41 ok ev]
  exact combine left right

theorem lib_append (live : needed (.seq a) = true)
    (left : Valid (.seq a) x) (right : Valid (.seq a) y) :
    Valid (.seq a) (op {} "LibList.append" [x,y]) := by
  apply construct
  intro ok
  have ev : compute {} "LibList.append" [x,y] = some (ls (x.args ++ y.args)) := by
    rw [left.2 live (both ok).1,right.2 live (both ok).2]
    rfl
  rw [compute_eq r67 ok ev]
  exact combine left right

theorem list_snoc (left : Valid (.seq a) x) (right : Valid a y) :
    Valid (.seq a) (op {} "&" [x,y]) := by
  apply construct
  intro ok
  rw [compute_eq (v := ls (x.args ++ [y])) r38 ok rfl]
  apply contents
  intro z mem
  rcases List.mem_append.mp mem with fromList | endOfList
  · exact left.1 z fromList
  · rw [List.mem_singleton.mp endOfList]
    exact right

theorem list_cons (left : Valid a x) (right : Valid (.seq a) y) :
    Valid (.seq a) (op {} "::" [x,y]) := by
  apply construct
  intro ok
  rw [compute_eq (v := ls (x :: y.args)) r47 ok rfl]
  apply contents
  intro z mem
  rcases List.mem_cons.mp mem with rfl | later
  · exact left
  · exact right.1 z later

theorem list_nil (a : Ty) : Valid (.seq a) (op {} "nil" []) := by
  rw [compute_eq (k := "nil") (xs := []) (v := ls []) r321 rfl rfl]
  exact contents (fun _ h => False.elim (List.not_mem_nil h))

theorem paired (left : Valid a x) (right : Valid b y) :
    Valid (.pair a b) (op {} "," [x,y]) := by
  apply construct
  intro ok
  rw [node_eq r42 ok]
  intro l r eq
  obtain ⟨rfl,rfl⟩ := pair_args (T.node.inj eq).2
  exact ⟨left,right⟩

theorem boxed (h : Valid a x) : Valid (.opt a) (op {} "Some" [x]) := by
  apply construct
  intro ok
  rw [node_eq r70 ok]
  exact fun _ => h

theorem empty (a : Ty) : Valid (.opt a) (op {} "None" []) := by
  rw [node_eq (k := "None") (xs := []) r69 rfl]
  exact fun ne => False.elim (ne rfl)

theorem fallback (d : Valid a x) (opt : Valid (.opt a) y) :
    Valid a (op {} "unsome_default" [x,y]) := by
  apply construct
  intro ok
  rw [compute_eq (v := y.orElseV x) r1013 ok rfl]
  unfold T.orElseV
  split
  · exact d
  · next ne => exact opt (fun eq => ne ((T.beq_iff _ _).mpr eq))

end JsProof.JSCert.Typed.Invariant.Shape
