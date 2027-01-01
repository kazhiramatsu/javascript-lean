import JRestoreBinder

/-! Ranges of computed operands used by implicit casts. These facts
concern representation, independently of the numeric result. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Restore
open Concrete Typed Erasure

open Objects

def Boxed (x : T) : Prop := ∃ v, x = .val v

theorem Boxed.payload {x} (box : Boxed x) : Payload x := by
  obtain ⟨v,rfl⟩ := box
  exact ⟨by simp [T.ok],by exact (by decide : ("" : String) ≠ "res"),fun _ => nofun⟩

theorem boxed (v : Slot "value") : Boxed v.val := by
  have kind := valueKind v
  rcases v with ⟨x,_⟩
  cases x with
  | val w => exact ⟨w,rfl⟩
  | _ => exact False.elim (kind rfl)

theorem rawText (x : Slot "string") : ∃ s, x.val = units s := by
  have t := named x .string
  rcases x with ⟨v,_⟩
  cases v with
  | val w =>
    cases w with
    | primitive d =>
      cases d with
      | text s => exact ⟨s,rfl⟩
      | _ => simp [T.ty] at t
    | _ => simp [T.ty] at t
  | _ => simp [T.ty] at t

theorem rawInt (v : Slot "int") : ∃ i, v.val = .z i := by
  have h := v.property
  simp (disch := decide) only [sortOK,misses,ok v] at h
  rcases v with ⟨x,_⟩
  cases x with
  | z i => exact ⟨i,rfl⟩
  | _ => exact False.elim (Bool.false_ne_true h)

theorem boxedInt (i : Int) : Boxed (op {} "JsNumber.of_int" [.z i]) := by
  refine ⟨.primitive (.number (.ofInt i)),?_⟩
  simp only [op,T.ok,List.all_cons,List.all_nil]
  rfl

theorem boxedCast (v : Slot "int") : Boxed (op {} "JsNumber.of_int" [v.val]) := by
  obtain ⟨i,e⟩ := rawInt v
  rw [e]
  exact boxedInt i

theorem sumPayload (x y : Slot "int") :
    Payload (op {} "JsNumber.of_int" [op {} "+" [x.val,y.val]]) := by
  obtain ⟨a,ea⟩ := rawInt x
  obtain ⟨b,eb⟩ := rawInt y
  have e : op {} "+" [x.val,y.val] = .z (a+b) := by
    simp only [op,List.all_cons,List.all_nil,ea,eb,T.ok]
    rfl
  rw [e]
  exact intPayload _

theorem negPayload (x : Slot "number") : Payload (op {} "JsNumber.neg" [x.val]) := by
  have t := named x .number
  rcases x with ⟨v,_⟩
  cases v with
  | val w =>
    cases w with
    | primitive d =>
      cases d with
      | number n =>
        have e : op {} "JsNumber.neg" [num n] = num n.negate := by
          simp only [op,T.ok,num,List.all_cons,List.all_nil]
          rfl
        change Payload (op {} "JsNumber.neg" [num n])
        rw [e]
        exact payload_literal (.number _)
      | _ => simp [T.ty] at t
    | _ => simp [T.ty] at t
  | _ => simp [T.ty] at t

theorem boxedCount {s : String} (v : Slot s) :
    Boxed (op {} "JsNumber.of_int" [op {} "length" [v.val]]) := by
  have e : op {} "length" [v.val] = .z v.val.args.length := by
    simp only [op,ok v,List.all_cons,List.all_nil]
    rfl
  rw [e]
  exact boxedInt _

theorem boxedSize (v : Slot "string") :
    Boxed (op {} "JsNumber.of_int" [op {} "String.length" [v.val]]) := by
  obtain ⟨u,eq⟩ := rawText v
  have e : op {} "String.length" [units u] = .z u.length := by
    simp only [op,units,T.ok,List.all_cons,List.all_nil]
    rfl
  rw [eq,e]
  exact boxedInt _

theorem boxedUnit (x : Slot "string") (k : Slot "int") :
    Boxed (op {} "string_sub" [x.val,k.val,op {} "1" []]) := by
  obtain ⟨s,hs⟩ := rawText x
  obtain ⟨i,hi⟩ := rawInt k
  rw [hs,hi]
  refine ⟨.primitive (.text ((s.drop i.toNat).take 1)),?_⟩
  change op {} "string_sub" [units s,.z i,.z 1] = _
  simp only [op,units,T.ok,List.all_cons,List.all_nil]
  rfl

theorem boxedConstant {x : T} (v : Boxed x) :
    Payload (op {} "attributes_data_intro_constant" [x]) := by
  obtain ⟨a,rfl⟩ := v
  have e : op {} "attributes_data_intro_constant" [.val a] =
      .attr (.data a false false false) := by
    simp only [op,T.ok,List.all_cons,List.all_nil]
    rfl
  rw [e]
  exact attrPayload _

theorem boxedFresh {x : T} (v : Boxed x) :
    Payload (op {} "attributes_data_intro_all_true" [x]) := by
  obtain ⟨a,rfl⟩ := v
  have e : op {} "attributes_data_intro_all_true" [.val a] = .attr (.fresh a) := by
    simp only [op,T.ok,List.all_cons,List.all_nil]
    rfl
  rw [e]
  exact attrPayload _

theorem boxedFlags {x : T} (v : Boxed x) (w e c : Bool) :
    Payload (op {} "attributes_data_intro" [x,flag w,flag e,flag c]) := by
  obtain ⟨a,rfl⟩ := v
  have eq : op {} "attributes_data_intro" [.val a,flag w,flag e,flag c] =
      .attr (.data a (flag w == yes) (flag e == yes) (flag c == yes)) := by
    simp only [op,bool_ok,T.ok,List.all_cons,List.all_nil]
    rfl
  rw [eq]
  exact attrPayload _

end JsProof.JSCert.Restore

#print axioms JsProof.JSCert.Restore.Boxed.payload
#print axioms JsProof.JSCert.Restore.boxed
#print axioms JsProof.JSCert.Restore.rawText
#print axioms JsProof.JSCert.Restore.rawInt
#print axioms JsProof.JSCert.Restore.boxedInt
#print axioms JsProof.JSCert.Restore.boxedCast
#print axioms JsProof.JSCert.Restore.sumPayload
#print axioms JsProof.JSCert.Restore.negPayload
#print axioms JsProof.JSCert.Restore.boxedCount
#print axioms JsProof.JSCert.Restore.boxedSize
#print axioms JsProof.JSCert.Restore.boxedUnit
#print axioms JsProof.JSCert.Restore.boxedConstant
#print axioms JsProof.JSCert.Restore.boxedFresh
#print axioms JsProof.JSCert.Restore.boxedFlags
