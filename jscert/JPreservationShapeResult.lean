import JPreservationShapeOp

/-!
Result records include an asVal-fixed slot. This is stronger than
recognizing result tags alone. In particular a successful normal
completion determines the exact prior resvalue even for Numbers.
-/
namespace JsProof.JSCert.Typed.Invariant.Shape
open Concrete Total Window
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

theorem represented {a x} (h : Has a x) : Valid a x := by
  induction h using Has.rec (motive_2 := fun ts xs _ => AllValid ts xs) with
  | apply sig _ args => exact apply_valid sig args
  | first _ ih => exact (ih _ _ rfl).1
  | second _ ih => exact (ih _ _ rfl).2
  | unbox _ ih =>
    exact ih (fun eq => (by decide : ("Some" : String) ≠ "None") (T.node.inj eq).1)
  | member _ pos ih => exact ih.1 _ pos
  | objectUpdate _ _ _ ih _ _ => exact ih
  | objectRemove _ _ ih _ => exact ih
  | readObj _ _ _ ih _ => exact Storage.SafeState.read ih _
  | abnormal =>
    exact fun _ _ eq => False.elim ((by decide : ("specret_out" : String) ≠ "specret_val")
      (T.node.inj eq).1)
  | nil => exact .nil
  | cons _ _ head tail => exact .cons head tail
  | _ => exact True.intro

theorem canonical {v : T} (h : Has .t_value v) : asVal v = v := represented h

theorem no_integer {v : T} (h : Has .t_value v) (i : Int) : v ≠ .z i :=
  Storage.no_raw_integer (represented h)

theorem answer_canonical {s v o : T} (h : Has (.reply .t_value) o)
    (same : o = answer s v) : asVal v = v :=
  represented h s v same

theorem exact_answer {s v o : T} (h : Has (.reply .t_value) o) (observed : Gives s v o) :
    o = answer s v := by
  obtain ⟨raw,rfl,eq⟩ := observed
  rw [answer_canonical h rfl] at eq
  rw [eq]

theorem list_form {a x} (h : Has (.seq a) x) (track : needed (.seq a) = true)
    (ok : x.ok = true) : x = ls x.args :=
  (represented h).2 track ok

theorem result_form {x} (h : Has .t_res x) (ok : x.ok = true) :
    ∃ k v l, x = .node "res" [k,v,l] ∧ asVal v = v :=
  represented h ok

theorem result_stable {x} (h : Has .t_res x) (ok : x.ok = true) : normal x = x := by
  obtain ⟨_,_,_,rfl,_⟩ := result_form h ok
  rfl

theorem value_stable {x} (h : Has .t_resvalue x) (ok : x.ok = true) : asVal x = x :=
  represented h ok

theorem slot_stable {x} (h : Has .t_res x) (ok : x.ok = true) :
    asVal (x.atN 1) = x.atN 1 := by
  obtain ⟨_,_,_,rfl,fixed⟩ := result_form h ok
  exact fixed

theorem normal_stable {s v} (n : Normal s v) (state : StateOK s) : asVal v = v :=
  value_stable (n.typed state) (n.clean state)

theorem read_slot {t x s v} (typed : Has .t_resvalue x) (n : Normal s v)
    (state : StateOK s) (out : op {} "out_ter" [t,op {} "res_normal" [x]] = normalOut s v) :
    t = s ∧ x = v := by
  have ok := node_inputs out
  obtain ⟨_,clean⟩ := both ok
  have fixed := value_stable typed (single_arg clean)
  have eq := read_normal out
  rw [fixed,normal_stable n state] at eq
  exact eq

end JsProof.JSCert.Typed.Invariant.Shape
