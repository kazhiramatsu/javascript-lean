import JSiteRep
import JSitePattern

/-!
Expose the representations of *stored* operands of an input. A clean
operation can compute a lossy representation, so the signature by itself
only licenses projection for entries actually dispatched to "node".
-/
namespace JsProof.JSCert.Typed.Total.Site
open Concrete SiteModel
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

def Fits {s : Ty} (x : E s) : Prop := Rep s x.val

theorem operand {k : String} {ts : List Ty} {s u : Ty} {xs : List T}
    (sig : Signature k ts s) (view : View s u)
    (r : route k xs.length = some (k, xs.length, "node"))
    (width : ts.length = xs.length) (h : Rep u (op {} k xs))
    (i : Nat) {a : Ty} (x : E a) (typeAt : ts[i]? = some a) (valueAt : xs[i]? = some x.val) :
    Rep a x.val := by
  have clean := inputs _ _ h.clean
  rw [(node_iff r k xs).mpr ⟨rfl, rfl, clean⟩] at h
  exact h.child (.operand sig view r width typeAt valueAt)

theorem payload {s : Ty} {k : String} {xs : List T} {v : T}
    (r : route k xs.length = some (k, xs.length, "compute"))
    (h : Rep s (op {} k xs)) (e : compute {} k xs = some v) : Rep s v := by
  have clean := inputs _ _ h.clean
  unfold route at r
  simpa [op, clean, r, e] using h

theorem returnArgs {a : Ty} (s : E .t_state) (x : E a) (h : Rep (.reply a) (F.ret_2 s x).val) :
    Rep .t_state s.val ∧ Rep a x.val := by
  have w : Rep (.reply a) (.node "specret_val" [s.val, x.val]) :=
    payload (k:="ret") (xs:=[s.val,x.val]) r486 h rfl
  exact ⟨w.child .retState, w.child .retValue⟩

theorem replyArgs {a : Ty} (s : E .t_state) (x : E a) (h : Rep (.reply a) (F.specret_val_2 s x).val) :
    Rep .t_state s.val ∧ Rep a x.val := by
  have w : Rep (.reply a) (.node "specret_val" [s.val, x.val]) :=
    payload (k:="specret_val") (xs:=[s.val,x.val]) r903 h rfl
  exact ⟨w.child .retState, w.child .retValue⟩

theorem descriptorArgs (s : E .t_state) (x : E .t_full_descriptor)
    (h : Rep (.reply .t_full_descriptor) (F.dret_2 s x).val) :
    Rep .t_state s.val ∧ Rep .t_full_descriptor x.val := by
  have w : Rep (.reply .t_full_descriptor) (.node "specret_val" [s.val, x.val]) :=
    payload (k:="dret") (xs:=[s.val,x.val]) r175 h rfl
  exact ⟨w.child .retState, w.child .retValue⟩

theorem terminalArgs (s : E .t_state) (x : E .t_res) (h : Rep .t_out (F.out_ter_2 s x).val) :
    Rep .t_state s.val ∧ Rep .t_res (normal x.val) := by
  have w : Rep .t_out (.node "out_ter" [s.val, normal x.val]) :=
    payload (k:="out_ter") (xs:=[s.val,x.val]) r379 h rfl
  exact ⟨w.child .outState, w.child .outResult⟩

theorem noResult (s : E .t_state) (h : Rep .t_out (F.out_void_1 s).val) :
    Rep .t_state s.val := by
  have w : Rep .t_out (.node "out_ter" [s.val, result "normal"]) :=
    payload (k:="out_void") (xs:=[s.val]) r380 h rfl
  exact w.child .outState

theorem headOfCons {a : Ty} (x : E a) (xs : E (.seq a))
    (h : Rep (.seq a) (F.sym47 x xs).val) : Rep a x.val := by
  have w : Rep (.seq a) (ls (x.val :: xs.val.args)) :=
    payload (k:="::") (xs:=[x.val,xs.val]) r47 h rfl
  exact w.child (.item (.head _))

theorem lastOfSnoc {a : Ty} (xs : E (.seq a)) (x : E a)
    (h : Rep (.seq a) (F.sym38 xs x).val) : Rep a x.val := by
  have w : Rep (.seq a) (ls (xs.val.args ++ [x.val])) :=
    payload (k:="&") (xs:=[xs.val,x.val]) r38 h rfl
  exact w.child (.item (List.mem_append_right _ (.head _)))

theorem transferRep {a : Ty} {x y : E a} (e : x = y) (h : Rep a y.val) :
    Rep a x.val := by rw [e]; exact h

end JsProof.JSCert.Typed.Total.Site
