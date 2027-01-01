import JSourceReadScan
import JSourceReadProgram

/-! A field parsed by the real source route is either a byte word or a
    validated quoted token. Thus no additional write condition remains
    at the Script boundary. -/

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Values Test262

variable {c : Char} {cs tail : List Char} {word : Text} {width : Nat}
  {line : Bool} {ts rev : Lex.Tokens} {n pos : Nat}

variable {xs ys : List Lex.Kind} {name : String}

theorem StringGet.tail_text {t : Lex.Kind} (ok : StringGet.Quoted (t :: xs)) :
    StringGet.Quoted xs := fun k h => ok k (List.mem_cons_of_mem t h)

theorem StringGet.field_text (ok : StringGet.Quoted xs)
    (read : StringExotic.Parser.field xs = some (word,ys)) : Text.Valid word := by
  rw [StringExotic.Parser.field.eq_def] at read
  split at read
  · cases read
    exact ok _ (by simp)
  · split at read
    · cases read
      exact StringGet.ascii _
    · cases read
  · cases read

theorem StringGet.write_text {value : Datum} (ok : StringGet.Quoted xs)
    (read : StringExotic.Parser.write name xs = some (some (word,value),ys)) :
    Text.Valid word := by
  rw [StringExotic.Parser.write.eq_def] at read
  split at read
  · split at read
    · obtain ⟨⟨k,rest⟩,field,read⟩ := Objects.Assign.bind_some_iff.mp read
      split at read
      · rename_i property after matched
        obtain ⟨⟨v,remaining⟩,_,read⟩ := Objects.Assign.bind_some_iff.mp read
        split at read <;> cases read
        rw [(Prod.mk.inj matched).1] at field
        exact StringGet.field_text (StringGet.tail_text ok) field
      · cases read
    · cases read
  · cases read

theorem StringGet.input_text {construct : Bool} (ok : StringGet.Quoted xs)
    (read : StringExotic.Parser.input xs = some ((construct,word),ys)) :
    StringGet.Quoted ys := by
  rw [StringExotic.Parser.input.eq_def] at read
  split at read <;> cases read
  all_goals
    intro k inside
    exact ok k (by simp [inside])

theorem StringGet.parsed {program : StringExotic.Program}
    (ok : StringGet.Quoted (ts.map Lex.Token.kind)) (read : StringExotic.parse ts = some program) :
    StringGet.ValidWrite program.setup := by
  rw [StringExotic.parse] at read
  split at read
  · next name xs head =>
      have clean : StringGet.Quoted xs := by
        rw [head] at ok
        exact StringGet.tail_text (StringGet.tail_text (StringGet.tail_text ok))
      obtain ⟨_,_,read⟩ := Objects.Assign.bind_some_iff.mp read
      obtain ⟨⟨⟨construct,s⟩,rest⟩,input,read⟩ := Objects.Assign.bind_some_iff.mp read
      have remaining := StringGet.input_text clean input
      split at read
      · rename_i object text after matched
        rw [(Prod.mk.inj matched).2] at remaining
        obtain ⟨⟨write,left⟩,store,read⟩ := Objects.Assign.bind_some_iff.mp read
        obtain ⟨⟨first,more⟩,_,read⟩ := Objects.Assign.bind_some_iff.mp read
        obtain ⟨_,_,read⟩ := Objects.Assign.bind_some_iff.mp read
        cases read
        intro k x eq
        change write = some (k,x) at eq
        rw [eq] at store
        exact StringGet.write_text (StringGet.tail_text remaining) store
      · cases read
  · cases read

theorem StringGet.valid_source {program : StringExotic.Program} {a b effective : String} {strict : Bool}
    (lex : LexedWith (DataViewNumericScan.lexCut a b) strict effective ts)
    (read : StringExotic.parse ts = some program) : StringGet.ValidWrite program.setup := by
  obtain ⟨_,_,_,_,tokens⟩ := lex
  exact StringGet.parsed (StringGet.lex_text tokens) read

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringGet.tail_text
#print axioms JsProof.JSCert.Source.StringGet.field_text
#print axioms JsProof.JSCert.Source.StringGet.write_text
#print axioms JsProof.JSCert.Source.StringGet.input_text
#print axioms JsProof.JSCert.Source.StringGet.parsed
#print axioms JsProof.JSCert.Source.StringGet.valid_source
