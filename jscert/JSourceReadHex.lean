import JSourceReadAtom

/-! A transparent description of the numeric scan's recursive hex tail.
    Its use in the public extension is checked by definitional equality. -/

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Values Test262

variable {c : Char} {cs tail : List Char} {word : Text} {width : Nat}
  {line : Bool} {ts rev : Lex.Tokens} {n pos : Nat}

private def hexDigit (c : Char) : Option Nat :=
  if digit c then some (c.toNat - 48)
  else if 65 ≤ c.toNat ∧ c.toNat ≤ 70 then some (c.toNat - 55)
  else if 97 ≤ c.toNat ∧ c.toNat ≤ 102 then some (c.toNat - 87)
  else none

private def hexTail : List Char → Nat → Option (Lex.Kind × Nat)
  | [],n => some (.decimal n,0)
  | ['n'],n => some (.bigint (.ofNat n),1)
  | ch :: rest,n => do
    let d ← hexDigit ch
    let (k,size) ← hexTail rest (16*n+d)
    return (k,1+size)

private theorem hex_not_text (read : hexTail cs n = some (.text word,width)) : False := by
  induction cs generalizing n width with
  | nil => cases read
  | cons hd rest ih =>
    by_cases suffix : hd :: rest = ['n']
    · rw [suffix,hexTail.eq_2] at read
      cases read
    rw [hexTail.eq_3 n hd rest (fun eq h => suffix (by rw [eq,h]))] at read
    obtain ⟨_,_,read⟩ := Objects.Assign.bind_some_iff.mp read
    obtain ⟨⟨k,len⟩,hex,eq⟩ := Objects.Assign.bind_some_iff.mp read
    cases eq
    exact ih hex

theorem StringGet.no_numeric_text
    (read : DataViewNumericScan.extended c cs = some (.text word,width,tail)) : False := by
  rw [DataViewNumericScan.extended.eq_def] at read
  obtain ⟨_,_,read⟩ := Objects.Assign.bind_some_iff.mp read
  dsimp only at read
  split at read
  case isTrue =>
    split at read
    case h_1 =>
      split at read
      case isTrue =>
        split at read
        · next first later eq =>
            obtain ⟨start,_,read⟩ := Objects.Assign.bind_some_iff.mp read
            obtain ⟨⟨k,len⟩,hex,eq⟩ := Objects.Assign.bind_some_iff.mp read
            cases eq
            apply hex_not_text (cs := later) (n := start) (width := len) (word := word)
            exact Eq.trans (by rfl') hex
        · cases read
      obtain ⟨_,_,read⟩ := Objects.Assign.bind_some_iff.mp read
      split at read <;> cases read
    obtain ⟨_,_,read⟩ := Objects.Assign.bind_some_iff.mp read
    split at read <;> cases read
  obtain ⟨_,_,read⟩ := Objects.Assign.bind_some_iff.mp read
  split at read <;> cases read

theorem StringGet.atom_text
    (read : DataViewNumericScan.atom line c cs = some (.text word,width,tail)) : Text.Valid word := by
  rw [DataViewNumericScan.atom] at read
  split at read
  · next token got =>
      cases read
      exact StringGet.view_text got
  · exact False.elim (StringGet.no_numeric_text read)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringGet.no_numeric_text
#print axioms JsProof.JSCert.Source.StringGet.atom_text
