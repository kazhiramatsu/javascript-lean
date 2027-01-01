import Test262StringExotic

/-! The fast lexer admits only ASCII in a plain quoted token.
    The escape-aware branch uses the existing UTF-16 theorem. -/

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Values Test262

variable {c : Char} {cs tail : List Char} {word : Text} {width : Nat}
  {line : Bool} {ts rev : Lex.Tokens} {n pos : Nat}

theorem StringGet.ascii (name : String) : Text.Valid (Assignments.ascii name) := by
  intro i mem
  rw [Assignments.ascii,List.mem_map] at mem
  obtain ⟨c,inside,rfl⟩ := mem
  rw [bytes,List.mem_map] at inside
  obtain ⟨b,_,rfl⟩ := inside
  have small : b.toNat < 256 := b.toNat_lt
  rw [Char.ofNat]
  split
  · change b.toNat < 65536
    omega
  · decide

theorem StringGet.plain (read : ArrayScan.plain c cs = some (word,tail)) :
    Text.Valid word := by
  induction cs generalizing word with
  | nil => cases read
  | cons hd rest ih =>
    rw [ArrayScan.plain] at read
    split at read
    · cases read
      exact fun i h => nomatch h
    split at read
    · next allow =>
        obtain ⟨⟨letters',remaining⟩,seen,eq⟩ := Objects.Assign.bind_some_iff.mp read
        cases eq
        have small := allow.1
        intro i mem
        rcases List.mem_cons.mp mem with rfl | later
        · omega
        exact ih seen _ later
    · cases read

theorem StringGet.array_text (read : ArrayScan.atom c cs = some (.text word,width,tail)) :
    Text.Valid word := by
  rw [ArrayScan.atom.eq_def] at read
  split at read
  · obtain ⟨⟨letters',remaining⟩,letters,eq⟩ := Objects.Assign.bind_some_iff.mp read
    cases eq
    exact StringGet.plain letters
  split at read
  · split at read
    split at read
    · obtain ⟨_,_,read⟩ := Objects.Assign.bind_some_iff.mp read
      dsimp only at read
      split at read
      · split at read <;>
          obtain ⟨_,_,read⟩ := Objects.Assign.bind_some_iff.mp read <;>
          cases read
      · cases read
    · cases read
  · split at read <;> first | cases read | split at read <;> cases read

theorem StringGet.line_text (read : ArrayLines.atom c cs = some (.text word,width,tail)) :
    Text.Valid word := by
  rw [ArrayLines.atom] at read
  split at read
  · next token ok =>
      cases read
      exact StringGet.array_text ok
  · obtain ⟨⟨letters',remaining⟩,letters,eq⟩ := Objects.Assign.bind_some_iff.mp read
    cases eq
    exact Text.quoted_valid letters

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringGet.ascii
#print axioms JsProof.JSCert.Source.StringGet.plain
#print axioms JsProof.JSCert.Source.StringGet.array_text
#print axioms JsProof.JSCert.Source.StringGet.line_text
