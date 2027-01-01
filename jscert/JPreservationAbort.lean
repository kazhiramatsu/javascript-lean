import JPreservationPredict

/-!
Automatic propagation is a competing derivation even for fully typed
inputs. Rule inversion rules it out here by inspecting the actual
continuation result slot, including the three normal completions.
-/
namespace JsProof.JSCert.Typed.Invariant.Window
open Concrete Total
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

variable {s c v x o e : T}

theorem single_ok (h : v.ok = true) : [v].all T.ok = true := by simp [h]
theorem both_ok {w} (h : v.ok = true) (g : w.ok = true) : [v,w].all T.ok = true :=
  by simp [h,g]

theorem single_arg {k} (h : (op {} k [v]).ok = true) : v.ok = true := by
  have a := inputs h
  simpa using a

theorem node_inputs {k xs tag ys}
    (eq : op {} k xs = .node tag ys) : xs.all T.ok = true := by
  cases ok : xs.all T.ok with
  | true => rfl
  | false =>
    have bad : op {} k xs = .fault k := by simp [op,ok]
    rw [bad] at eq
    cases eq

theorem quiet {k xs post} (h : Predict s c k xs post) :
    outAt (.node k.spelling xs) = absent ∨
    ∃ t w, outAt (.node k.spelling xs) = present (normalOut t w) := by
  cases h with
  | @readResult v _ => exact .inr ⟨s,v,rfl⟩
  | @resume t w _ _ => exact .inr ⟨t,w,rfl⟩
  | @cleanup t _ w _ _ _ _ => exact .inr ⟨t,w,rfl⟩
  | _ => exact .inl rfl

theorem aborted {k : String}
    (r : route k 1 = some (k,1,"compute"))
    (run : compute {} k [e] = some (outAt e))
    (guard : op {} k [e] = op {} "Some" [v])
    (test : op {} "abort" [v] = yes) : Agrees s c e o := by
  intro j xs post _ _ pred code
  have vok := single_arg (k := "abort") (v := v) (by rw [test]; exact Primitive.clean (.boolean true))
  rw [node_eq r70 (single_ok vok)] at guard
  rw [compute_eq r (node_inputs guard) run,code] at guard
  rcases quiet pred with empty | ⟨t,w,normal⟩
  · rw [empty] at guard
    exact False.elim ((by decide : ("None" : String) ≠ "Some") (T.node.inj guard).1)
  · rw [normal] at guard
    have eq := singleton (T.node.inj guard).2
    subst v
    have normal_ok : op {} "abort" [normalOut t w] = no :=
      compute_eq r74 (single_ok vok) rfl
    rw [normal_ok] at test
    cases test


end JsProof.JSCert.Typed.Invariant.Window
