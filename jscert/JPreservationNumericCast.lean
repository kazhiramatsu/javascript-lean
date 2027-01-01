import JPreservationNumericSelect
import JPreservationLocalGet
import JSourceBlockedOutput

/-!
Primitive Number conversion leaves the value and state unchanged.
The object alternative is excluded from every derivation by the
representation theorem for a clean object pointer.
-/
namespace JsProof.JSCert.Typed.Invariant.Numeric
open Concrete Total Total.Heap Window Control Values
open Script.Global (Expression quiet quiet_normal)
open Local (Response Query)
open JsProof.JSCert.Source
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
  {s t l v w a b c : T} {x y z : Number}

def number (x : Number) : E .t_number := ⟨num x,.number x⟩
def primitive (x : Number) : E .t_prim := ⟨num x,(Primitive.number x).typed⟩
def value (x : Number) : E .t_value := ⟨num x,(Value.primitive (s := absent) (.number x)).typed⟩

theorem clean (x : Number) : (num x).ok = true := by simp [num,T.ok]

theorem value_eq (x : Number) : (F.value_prim_1 (primitive x)).val = num x :=
  compute_eq r1016 (single_ok (clean x)) rfl

theorem primitive_eq {n : E .t_number} (h : n.val = num x) :
    (F.prim_number_1 n).val = num x := by
  change op {} "prim_number" [n.val] = _
  rw [h]
  exact compute_eq r439 (single_ok (clean _)) rfl

theorem cast {p : E .t_prim} (h : p.val = num x) :
    (F.convert_prim_to_number_1 p).val = num x := by
  change op {} "convert_prim_to_number" [p.val] = _
  rw [h]
  exact compute_eq r152 (single_ok (clean _)) rfl

theorem to_number (state : StateOK st.val) (x : Number) :
    Response cfg st cx (.node "spec_to_number" [num x]) (normalOut st.val (num x)) := by
  constructor
  · let n := F.convert_prim_to_number_1 (primitive x)
    refine ⟨F.spec_to_number_1 (F.value_prim_1 (primitive x)), F.out_ter_2 st n,
      ?_,Forced.emit state.clean (primitive_eq (n := n) (cast (p := primitive x) rfl)),
      .red_spec_to_number_prim _ _ _ _ rfl⟩
    change op {} _ [(F.value_prim_1 (primitive x)).val] = _
    rw [value_eq]
    exact node_eq r891 (single_ok (clean x))
  · intro term o run code
    cases at_spec_to_number run code (quiet rfl) with
    | red_spec_to_number_object _ _ ptr _ _ _ _ =>
      exact False.elim (Forced.not_pointer (p := ptr) (d := .number x)
        (singleton (unwrap r891 code).2))
    | red_spec_to_number_prim _ _ p n eq =>
      have raw := Forced.primitive (p := p) (d := .number x) (singleton (unwrap r891 code).2)
      rw [eq]
      exact Forced.emit state.clean (primitive_eq (n := F.convert_prim_to_number_1 p) (cast raw))

theorem to_primitive (state : StateOK st.val) (x : Number) :
    Response cfg st cx (.node "spec_to_primitive" [num x,absent]) (normalOut st.val (num x)) := by
  constructor
  · refine ⟨F.spec_to_primitive_2 (F.value_prim_1 (primitive x)) F.None_0,
      F.out_ter_2 st (primitive x),?_,
      Forced.emit state.clean (x := (primitive x).val) rfl,
      .red_spec_to_primitive_pref_prim _ _ _ _⟩
    have noneEq : (@F.None_0 .t_preftype).val = absent := node_eq (xs := []) r69 rfl
    change op {} _ [(F.value_prim_1 (primitive x)).val,(@F.None_0 .t_preftype).val] = _
    rw [value_eq,noneEq]
    exact node_eq r895 (both_ok (clean x) (goodAtom _))
  · intro term o run code
    cases at_spec_to_primitive run code (quiet rfl) with
    | red_spec_to_primitive_pref_object _ _ ptr _ _ _ =>
      exact False.elim (Forced.not_pointer (p := ptr) (d := .number x)
        (pair_args (unwrap r895 code).2).1)
    | red_spec_to_primitive_pref_prim _ _ p _ =>
      exact Forced.emit state.clean (Forced.primitive (p := p) (d := .number x)
        (pair_args (unwrap r895 code).2).1)

end JsProof.JSCert.Typed.Invariant.Numeric
