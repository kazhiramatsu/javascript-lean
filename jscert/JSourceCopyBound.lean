import JSourceCopyEffects

/-! The pinned grammar checks a bound on the initial receiver.
    In conjunction with the machine's range check this bounds every
    read. No agreement cutoff is added to the replay checker. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Objects Values
open JsProof.Test262
open Objects.TypedArrays.Transfer
open TypedSetPrimitive (Task Memory)
open TypedArrayFamily (Family)
open TypedArrayStates (targetId)
open ArraySearch (truncate toLength)
open Assign (lengthKey indexKey)

open TypedSetPrimitive (ops)
variable {k : Family} {a : Task} {str : Text} {d : StringCopy.Plan}
  {z h t : Memory} {o : Object} {i index len : Nat}

open TypedSetPrimitive (Tokens)
open Assign (bind_some_iff)

private theorem held {p : Prop} [Decidable p] {u : Unit}
    (ok : guard (f:=Option) p = some u) : p := by
  by_cases h : p
  · exact h
  rw [guard,ite_eq_right h] at ok
  cases ok

def StringCopy.Simple (x : Objects.Value) :=
  x = .undef ∨ ∃ n, x = .primitive (.number n)

theorem StringCopy.offset {ts rest : Tokens} {x : Objects.Value}
    (parsed : TypedSetGate.Read.offset .bare ts = some (x,rest)) :
    StringCopy.Simple x := by
  rw [TypedSetGate.Read.offset] at parsed
  split at parsed
  · split at parsed
    · cases parsed
    · rw [ite_eq_right (by decide : TypedSetGate.Setup.bare ≠ .offset)] at parsed
      obtain ⟨⟨v,_⟩,_,last⟩ := bind_some_iff.mp parsed
      cases v <;> cases last
      exact .inr ⟨_,rfl⟩
  · cases parsed; exact .inl rfl

theorem StringCopy.setter {id : String} {ts rest : Tokens} {x y : Objects.Value}
    (parsed : TypedSetPrimitive.Read.setter id ts = some ((x,y),rest)) :
    StringCopy.Simple y := by
  obtain ⟨_,_,rest⟩ := bind_some_iff.mp parsed
  obtain ⟨⟨_,_⟩,_,rest⟩ := bind_some_iff.mp rest
  obtain ⟨⟨_,_⟩,offset,rest⟩ := bind_some_iff.mp rest
  obtain ⟨_,_,last⟩ := bind_some_iff.mp rest
  cases last
  exact StringCopy.offset offset

theorem StringCopy.tasks {n : Nat} {seen : List String} {ts : Tokens} {xs : List Task}
    (parsed : TypedSetPrimitive.Read.tasks k n seen ts = some xs)
    (hit : a ∈ xs) : a.before.length ≤ 10 ∧ StringCopy.Simple a.offset := by
  induction n generalizing seen ts xs with
  | zero => cases parsed
  | succ n ih =>
    rw [TypedSetPrimitive.Read.tasks] at parsed
    split at parsed
    · cases parsed; cases hit
    obtain ⟨⟨_,_⟩,_,rest⟩ := bind_some_iff.mp parsed
    obtain ⟨_,_,rest⟩ := bind_some_iff.mp rest
    obtain ⟨⟨_,_⟩,_,rest⟩ := bind_some_iff.mp rest
    obtain ⟨_,bound,rest⟩ := bind_some_iff.mp rest
    obtain ⟨_,_,rest⟩ := bind_some_iff.mp rest
    obtain ⟨⟨⟨_,_⟩,_⟩,setter,rest⟩ := bind_some_iff.mp rest
    obtain ⟨⟨_,_⟩,_,rest⟩ := bind_some_iff.mp rest
    obtain ⟨_,tail,result⟩ := bind_some_iff.mp rest
    cases result
    cases hit with
    | head => exact ⟨held bound,StringCopy.setter setter⟩
    | tail _ mem => exact ih tail mem

theorem StringCopy.bound {ts : Tokens} {p : TypedSetPrimitive.Program}
    (parsed : TypedSetPrimitive.parse ts = some p)
    (hit : a ∈ p.tasks) : a.before.length ≤ 10 ∧ StringCopy.Simple a.offset := by
  obtain ⟨⟨_,_⟩,_,rest⟩ := bind_some_iff.mp parsed
  obtain ⟨_,batch,result⟩ := bind_some_iff.mp rest
  cases result
  exact StringCopy.tasks batch hit

theorem StringCopy.Begins.size {start : Nat}
    (begins : StringCopy.Begins a k str d o start) (small : a.before.length ≤ 10) :
    str.length ≤ 10 :=
  Nat.le_trans (Nat.le_add_right str.length start) (Nat.le_trans begins.fit small)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringCopy.offset
#print axioms JsProof.JSCert.Source.StringCopy.setter
#print axioms JsProof.JSCert.Source.StringCopy.tasks
#print axioms JsProof.JSCert.Source.StringCopy.bound
#print axioms JsProof.JSCert.Source.StringCopy.Begins.size
