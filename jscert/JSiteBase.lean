import JAccessorSite
import JProofNumbers

/-!
Forward use of a totality theorem needs evidence for its arguments.
Conversely a previous positive guard or a clean outer input certifies
its immediate components because op rejects an internal fault first.
This converse does not infer success from a failed or negated guard.
-/
namespace JsProof.JSCert.Typed.Total.Site
open Concrete Objects Values
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

theorem inputs (k : String) (xs : List T) (h : (op {} k xs).ok = true) :
    xs.all T.ok = true := by
  cases e : xs.all T.ok with
  | true => rfl
  | false => simp [op, e, T.ok] at h

theorem first {x : T} {xs : List T} (h : (x :: xs).all T.ok = true) :
    x.ok = true := (Bool.and_eq_true _ _ |>.mp h).1

theorem rest {x : T} {xs : List T} (h : (x :: xs).all T.ok = true) :
    xs.all T.ok = true := (Bool.and_eq_true _ _ |>.mp h).2

theorem positive {x : E .t_bool} (h : holds x) : x.val.ok = true := by
  rw [show x.val = yes from h]
  simp [yes, flag, T.ok]

theorem transfer {a : Ty} {x y : E a} (e : x = y) (ok : y.val.ok = true) :
    x.val.ok = true := by rw [e, ok]

theorem alternatives {s : Ty} (p : Prop) (x y : E s)
    (a : x.val.ok = true) (b : y.val.ok = true) :
    (choose p x y).val.ok = true := by
  unfold choose
  split <;> assumption

private theorem calcEq {k : String} {xs : List T} {v : T}
    (r : route k xs.length = some (k, xs.length, "compute"))
    (ok : xs.all T.ok = true) (hv : compute {} k xs = some v) :
    op {} k xs = v := by
  unfold route at r
  simpa [op, ok, r] using congrArg (fun z => z.getD (.fault k)) hv

theorem freshObject (p : E .t_value) (c : E .t_string)
    (hp : p.val.ok = true) (hc : c.val.ok = true) :
    IsObj (F.object_new_2 p c).val := by
  have made : (F.object_new_2 p c).val = newObject p.val c.val :=
    calcEq (k:="object_new") (xs:=[p.val,c.val]) r350 (by simp [hp,hc]) rfl
  rw [made]
  exact newOK _ hc

theorem unitInt : F.sym45.val = .z 1 :=
  calcEq (k:="1") (xs:=[]) r45 rfl rfl

theorem undefValue : (F.value_prim_1 F.undef_0).val = .val .undef := by
  have e : F.undef_0.val = undef := calcEq (k:="undef") (xs:=[]) r1012 rfl rfl
  change op {} "value_prim" [F.undef_0.val] = _
  rw [e]
  exact calcEq r1016 (by simp [undef, T.ok]) rfl

theorem lengthInt {a : Ty} (xs : E (.seq a)) (ok : xs.val.ok = true) :
    (F.length_1 xs).val = .z xs.val.args.length :=
  calcEq (k:="length") (xs:=[xs.val]) r305 (by simp [ok]) rfl

theorem numberValue (z : E .t_int) (i : Int) (e : z.val = .z i) :
    (F.value_prim_1 (F.prim_number_1 (F.JsNumber_of_int_1 z))).val =
      .val (.primitive (.number (.ofInt i))) := by
  have n : (F.JsNumber_of_int_1 z).val = num (.ofInt i) := by
    change op {} "JsNumber.of_int" [z.val] = _
    rw [e]
    exact calcEq r62 (by simp [T.ok]) rfl
  have p : (F.prim_number_1 (F.JsNumber_of_int_1 z)).val = num (.ofInt i) := by
    change op {} "prim_number" [(F.JsNumber_of_int_1 z).val] = _
    rw [n]
    exact calcEq r439 (by simp [num, T.ok]) rfl
  change op {} "value_prim" [(F.prim_number_1 (F.JsNumber_of_int_1 z)).val] = _
  rw [p]
  exact calcEq r1016 (by simp [num, T.ok]) rfl

theorem equalTo {a : Ty} (x : E a) (ok : x.val.ok = true) :
    (F.eqSection_1 x).val = .node "eqSection" [x.val] := by
  have r := r184
  unfold route at r
  change op {} "eqSection" [x.val] = _
  simp [op, r, ok]

theorem getterObject (x : E .t_object) (v : E .t_builtin_get_own_prop)
    (obj : IsObj x.val) (ok : v.val.ok = true) :
    IsObj (F.object_with_get_own_property_2 x v).val := by
  have e : (F.object_with_get_own_property_2 x v).val = setSlot x.val "object_get_own_prop_" v.val :=
    calcEq (k:="object_with_get_own_property") (xs:=[x.val, v.val]) r370 (by simp [obj.clean, ok]) rfl
  rw [e]
  exact obj.slotSet _ ok

theorem noneVal (s : Ty) : (@F.None_0 s).val = absent := by
  change op {} "None" [] = _
  have r := r69
  unfold route at r
  simp [op, r, absent, atom]

theorem falseFlag : F.false_0.val = no :=
  calcEq (k:="false") (xs:=[]) r286 rfl rfl

theorem someFalse : (F.Some_1 F.false_0).val = present no := by
  change op {} "Some" [F.false_0.val] = _
  have r := r70
  unfold route at r
  simp [op, falseFlag, r, present, no, flag, T.ok]

/-- Optional hypotheses, recorded separately from proofs using only guards.
The input fields of a judgment are its starting state, context and code. -/
def Inputs : Judgment → Prop
  | .javascript p _ => p.val.ok = true
  | .prog s c p _ => s.val.ok = true ∧ c.val.ok = true ∧ p.val.ok = true
  | .stat s c p _ => s.val.ok = true ∧ c.val.ok = true ∧ p.val.ok = true
  | .expr s c p _ => s.val.ok = true ∧ c.val.ok = true ∧ p.val.ok = true
  | .spec s c p _ => s.val.ok = true ∧ c.val.ok = true ∧ p.val.ok = true

def Output : Judgment → Prop
  | .javascript _ o | .prog _ _ _ o | .stat _ _ _ o | .expr _ _ _ o => o.val.ok = true
  | .spec _ _ _ o => o.val.ok = true

/-- This is a local induction hypothesis about a *previous* child only.
The proof generator checks the original premise IDs and supplies all three
clean inputs before using its result. Preservation remains a phase-3 goal. -/
structure Earlier (cfg : Input) (j : Judgment) : Prop where
  child : Derives cfg j
  preservation : Derives cfg j → Inputs j → Output j

theorem Earlier.answer {cfg : Input} {j : Judgment}
    (h : Earlier cfg j) (inputs : Inputs j) : Output j :=
  h.preservation h.child inputs

end JsProof.JSCert.Typed.Total.Site
