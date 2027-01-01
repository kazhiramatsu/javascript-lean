import JPreservationSwitchFields
import JPreservationLabel
import JPreservationLoopGuards

/-!
The source of each continuation is a real terminal result. The typed
slot inversion also covers numeric payloads. A break or continue may
carry an empty slot, unlike throw.
-/
namespace JsProof.JSCert.Typed.Invariant.Switch
open Concrete Total Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : St} {cx : Ctx} {p : Ext} {o u : Out}

structure Report (st : St) (o : Out) (r : T) : Prop where
  state : StateOK st.val
  result : Result st.val r
  actual : o.val = done st.val r

abbrev Regular (st : St) (o : Out) (m : Saved) := Report st o (result "normal" m.val)

structure Transfer (st : St) (o : Out) (r : T) : Prop extends Report st o r where
  abrupt : Sequence.Abrupt r
  nonthrow : (r.atN 0).tag ≠ "restype_throw"

variable {r : T} {s : St} {v m : Saved} {res : E .t_res}

def Report.record (h : Report st o r) : E .t_res := ⟨r,h.result.typed h.state⟩

theorem Report.clean (h : Report st o r) : o.val.ok = true :=
  h.actual.symm ▸ Outcome.clean (.terminated h.state h.result)

theorem Report.identify (h : Report st o r) : F.out_ter_2 st h.record = o :=
  Subtype.ext ((emit h.state h.result).trans h.actual.symm)

theorem Report.read (h : Report st o r) (eq : F.out_ter_2 s res = o) :
    s = st ∧ res = h.record := by
  obtain ⟨state,value⟩ := Sequence.read_result (v := res)
    ((congrArg Subtype.val eq).trans h.actual)
  exact ⟨Subtype.ext state,Subtype.ext value⟩

theorem Regular.value (h : Regular st o m) : Normal st.val m.val := by
  rcases terminal_cases h.result with ⟨x,ok,eq⟩ | ⟨bad,_⟩
  · have same : asVal m.val = asVal x := congrArg (fun t => t.atN 1) eq
    rw [Shape.normal_stable ok h.state] at same
    have stable := Shape.value_stable m.property
      (asVal_clean (same.symm ▸ ok.clean h.state))
    rw [stable] at same
    exact same.symm ▸ ok
  · exact False.elim (bad rfl)

theorem Regular.identify (h : Regular st o m) : F.out_ter_2 st (F.res_normal_1 m) = o :=
  Subtype.ext ((emit_normal h.state h.value).trans h.actual.symm)

theorem Regular.recover (h : Regular st o m) (eq : F.out_ter_2 s (F.res_normal_1 v) = o) :
    s = st ∧ v = m := by
  obtain ⟨state,value⟩ := Shape.read_slot v.property h.value h.state
    ((congrArg Subtype.val eq).trans h.actual)
  exact ⟨Subtype.ext state,Subtype.ext value⟩

theorem Regular.normal (h : Regular st o m) : F.res_type_1 h.record = F.restype_normal_0 :=
  (Loop.normal_iff (x := h.record) h.state h.result).mpr rfl

theorem abrupt_iff (h : Report st o r) :
    holds (F.abrupt_res_1 h.record) ↔ Sequence.Abrupt r := by
  change op {} "abrupt_res" [r] = yes ↔ _
  rw [compute_eq (v := flag (r.atN 0 != atom "restype_normal"))
    r79 (single_ok (h.result.clean h.state)) rfl]
  have result := h.result
  cases result with
  | normal =>
    change no = yes ↔ _
    exact ⟨fun h => (by cases h),fun exit => False.elim (exit rfl)⟩
  | raised => exact ⟨fun _ => (by decide : ("restype_throw" : String) ≠ "restype_normal"),fun _ => rfl⟩
  | returned => exact ⟨fun _ => (by decide : ("restype_return" : String) ≠ "restype_normal"),fun _ => rfl⟩
  | stopped => exact ⟨fun _ => (by decide : ("restype_break" : String) ≠ "restype_normal"),fun _ => rfl⟩
  | continued => exact ⟨fun _ => (by decide : ("restype_continue" : String) ≠ "restype_normal"),fun _ => rfl⟩

theorem Transfer.reject (h : Transfer st o r)
    (eq : F.out_ter_2 s (F.res_normal_1 v) = o) : False := by
  have stored := normal_stored ((congrArg Subtype.val eq).trans h.actual)
  exact h.abrupt (by rw [stored.2]; rfl)

theorem Transfer.not_normal (h : Transfer st o r) :
    F.res_type_1 h.record ≠ F.restype_normal_0 := by
  intro eq
  have test := (Loop.normal_iff (x := h.record) h.state h.result).mp eq
  exact h.abrupt (beq_iff_eq.mp test)

theorem Transfer.not_throw (h : Transfer st o r) :
    F.res_type_1 h.record ≠ F.restype_throw_0 := by
  intro eq
  have code : F.restype_throw_0.val = atom "restype_throw" :=
    node_eq (k := "restype_throw") (xs := []) r481 rfl
  have test := (Loop.type_iff (x := h.record) h.state h.result code).mp eq
  exact h.nonthrow (beq_iff_eq.mp test)

theorem Transfer.caught (h : Transfer st o r) :
    ((r.atN 0).tag != "restype_normal" && (r.atN 0).tag != "restype_throw") = true := by
  simp
  exact ⟨h.abrupt,h.nonthrow⟩

theorem Transfer.write (h : Transfer st o r) (saved : Sequence.Saved st.val m.val) :
    (F.out_ter_2 st (F.res_overwrite_value_if_empty_2 m h.record)).val =
      done st.val (Sequence.fill m.val r) := by
  change op {} "out_ter" [st.val,op {} "res_overwrite_value_if_empty" [m.val,r]] = _
  rw [Sequence.overwrite (saved.normal.clean h.state) (h.result.clean h.state)]
  exact emit h.state (Sequence.preserve saved h.result)

end JsProof.JSCert.Typed.Invariant.Switch
