import JSourceArgumentsCaller
import JSourceLiterals

/-! The descending cursor stops at negative one. Every positive step has a uniquely determined actual argument. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open JsProof.Flow

open Concrete Typed
open Typed.Total Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open ForLoop.Reference (labels)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Concrete.Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {v : Flow.Val} {n : Nat}

open Typed.Total.Heap Local
open Script.Global (Expression quiet quiet_normal)
variable {post : E .t_state} {e : Expression} {out : E .t_out}
  {l d k x y a : T} {strict : Bool} {args : E (.seq .t_value)}
  {env : E .t_env_loc} {key : E .t_string}

open Script.Global (six seven nil_eq bit_out false_bit)
variable {mid : E .t_state} {xs rest : T}

variable {value : E .t_value} {m u z : T} {free : Bool}
open Script.Global (arguments spelling)


open WithStmt (pointer boxed_value pointer_clean)

variable {fn : E .t_object_loc} {names : E (.seq .t_string)}

open Objects (Descriptor Object)
open Script.Global (text_clean atom_clean)
variable {o : Object} {desc : Descriptor} {word : Values.Text}
  {ptr : E .t_object_loc} {fail : E .t_bool} {fields : E .t_descriptor}
  {scope : E (.seq .t_env_loc)} {vs : List Flow.Val} {s t : T}

open Erasure (Payload payload_literal)

variable {attr : E .t_attributes} {result : E .t_out} {bit : E .t_bool}

open Script.Global (eight)
variable {i j count : Nat} {cursor : E .t_int} {aliases : E (.seq .t_string)}
  {aType : Ty} {seq : E (.seq aType)} {element : E aType}

structure ArgObject.Inputs (names : E (.seq .t_string)) (args : E (.seq .t_value))
    (scope : E (.seq .t_env_loc)) : Prop where
  formal : names.val.ok = true
  actual : args.val.ok = true
  environment : scope.val.ok = true
  member : ∀ i, i < names.val.args.length →
    ∃ key : E .t_string, names.val.args[i]? = some key.val

def ArgObject.index (count : Nat) := T.z ((count : Int) - 1)

theorem ArgObject.index_ok (count : Nat) : (ArgObject.index count).ok = true := by
  simp [ArgObject.index,T.ok]

theorem ArgObject.successor (i : Nat) : ArgObject.index (i+1) = .z i := by
  unfold ArgObject.index
  congr 1
  omega

theorem ArgObject.decrement (atIndex : cursor.val = .z i) :
    (F.sym43 cursor F.sym45).val = ArgObject.index i := by
  have one : F.sym45.val = .z 1 := compute_eq (xs:=[]) r45 rfl rfl
  change op {} "-" [cursor.val,F.sym45.val] = _
  rw [atIndex,one]
  exact compute_eq r43 (both_ok (by simp [T.ok]) (by simp [T.ok])) rfl

theorem ArgObject.negative (pos : cursor.val = ArgObject.index count) :
    holds (F.sym48 cursor F.sym44) ↔ count = 0 := by
  have zero : F.sym44.val = .z 0 := compute_eq (xs:=[]) r44 rfl rfl
  change op {} "<" [cursor.val,F.sym44.val] = yes ↔ _
  rw [pos,zero,HeapReplay.holds_iff (v:=decide ((count : Int) - 1 < 0)) r48 rfl]
  simp only [both_ok (ArgObject.index_ok count) (show (T.z 0).ok = true by simp [T.ok]),
    true_and,decide_eq_true_eq]
  omega

theorem ArgObject.past (pos : cursor.val = .z i) (ok : names.val.ok = true)
    (done : names.val.args.length ≤ i) : holds (F.sym51 cursor (F.length_1 names)) := by
  have size : (F.length_1 names).val = .z names.val.args.length :=
    compute_eq r305 (single_ok ok) rfl
  change op {} ">=" [cursor.val,(F.length_1 names).val] = yes
  rw [pos,size,HeapReplay.holds_iff (v:=decide ((i : Int) ≥ (names.val.args.length : Int))) r51 rfl]
  exact ⟨by simp [T.ok],decide_eq_true (by omega)⟩

theorem ArgObject.none_left (pos : cursor.val = ArgObject.index 0) :
    ¬ holds (F.ZNth_3 cursor seq element) := by
  change ¬ op {} "ZNth" [cursor.val,seq.val,element.val] = yes
  rw [pos,HeapReplay.holds_iff (v:=false) r73 rfl]
  exact fun h => Bool.noConfusion h.2

theorem ArgObject.selection (pos : cursor.val = .z i) :
    holds (F.ZNth_3 cursor seq element) ↔
      seq.val.ok = true ∧ element.val.ok = true ∧ seq.val.args[i]? = some element.val := by
  change op {} "ZNth" [cursor.val,seq.val,element.val] = yes ↔ _
  rw [pos,HeapReplay.holds_iff
    (v:=((i : Int) ≥ 0 && seq.val.args[((i : Int)).toNat]? == some element.val)) r73 rfl]
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,Int.natCast_nonneg,decide_true,
    Int.toNat_natCast,true_and,and_true]
  cases seq.val.args[i]? with
  | none => simp [T.ok]
  | some val =>
    change ((T.z i).ok = true ∧ seq.val.ok = true ∧ element.val.ok = true) ∧
      (val == element.val) = true ↔ _
    simp [T.ok,T.beq_iff,and_assoc]

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ArgObject.index_ok
#print axioms JsProof.JSCert.Source.ArgObject.successor
#print axioms JsProof.JSCert.Source.ArgObject.decrement
#print axioms JsProof.JSCert.Source.ArgObject.negative
#print axioms JsProof.JSCert.Source.ArgObject.past
#print axioms JsProof.JSCert.Source.ArgObject.none_left
#print axioms JsProof.JSCert.Source.ArgObject.selection
