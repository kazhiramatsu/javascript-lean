import JSourceReadHex

/-! Preserve the UTF-16 bound over comments, fuel, reversed accumulators
    and the two source pieces accepted by the profile. -/

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Values Test262

variable {c : Char} {cs tail : List Char} {word : Text} {width : Nat}
  {line : Bool} {ts rev : Lex.Tokens} {n pos : Nat}

def StringGet.Quoted (xs : List Lex.Kind) :=
  ∀ w, Lex.Kind.text w ∈ xs → Text.Valid w

theorem StringGet.empty : StringGet.Quoted [] :=
  fun _ h => nomatch h

theorem StringGet.token {kind : Lex.Kind} (pos : Nat)
    (ok : StringGet.Quoted (rev.map Lex.Token.kind))
    (taken : DataViewNumericScan.atom line c cs = some (kind,width,tail)) :
    StringGet.Quoted ((⟨kind,pos,line⟩ :: rev).map Lex.Token.kind) := by
  intro w h
  change Lex.Kind.text w ∈ kind :: rev.map Lex.Token.kind at h
  rcases List.mem_cons.mp h with rfl | inside
  · exact StringGet.atom_text taken
  exact ok w inside

theorem StringGet.scan_text (ok : StringGet.Quoted (rev.map Lex.Token.kind))
    (read : DataViewNumericScan.scan pos line rev n cs = some ts) :
    StringGet.Quoted (ts.map Lex.Token.kind) := by
  induction n generalizing pos line rev cs with
  | zero =>
    cases cs with
    | nil =>
      cases read
      simpa only [List.map_reverse,StringGet.Quoted,List.mem_reverse] using ok
    | cons => cases read
  | succ n ih =>
    rw [DataViewNumericScan.scan.eq_def] at read
    split at read <;> try (simp only [Nat.succ.injEq] at *; subst_vars)
    · cases read
      simpa only [List.map_reverse,StringGet.Quoted,List.mem_reverse] using ok
    · cases read
    · exact ih ok read
    · obtain ⟨⟨size,hasLine,rest⟩,_,read⟩ := Objects.Assign.bind_some_iff.mp read
      exact ih ok read
    · split at read
      · exact ih ok read
      · obtain ⟨_,_,read⟩ := Objects.Assign.bind_some_iff.mp read
        obtain ⟨⟨kind,size,rest⟩,taken,read⟩ := Objects.Assign.bind_some_iff.mp read
        exact ih (StringGet.token pos ok taken) read

theorem StringGet.first_text {a : String} (read : DataViewNumericScan.first a = some ts) :
    StringGet.Quoted (ts.map Lex.Token.kind) := by
  rw [DataViewNumericScan.first,DataViewNumericScan.initial] at read
  obtain ⟨_,_,read⟩ := Objects.Assign.bind_some_iff.mp read
  exact StringGet.scan_text (rev := []) StringGet.empty read

theorem StringGet.second_text {a b : String} (read : DataViewNumericScan.second a b = some ts) :
    StringGet.Quoted (ts.map Lex.Token.kind) := by
  rw [DataViewNumericScan.second,DataViewNumericScan.continuation] at read
  split at read
  · cases read
    exact StringGet.empty
  · obtain ⟨_,_,read⟩ := Objects.Assign.bind_some_iff.mp read
    obtain ⟨_,_,read⟩ := Objects.Assign.bind_some_iff.mp read
    exact StringGet.scan_text (rev := []) StringGet.empty read

theorem StringGet.lex_text {a b src : String}
    (read : DataViewNumericScan.lexCut a b src = .ok ts) :
    StringGet.Quoted (ts.map Lex.Token.kind) := by
  rw [DataViewNumericScan.lexCut] at read
  split at read
  · rw [DataViewNumericScan.combine.eq_def] at read
    split at read
    · next left right l r =>
        split at read
        · cases read
        cases read
        intro w h
        rw [List.map_append,List.mem_append] at h
        exact h.elim (StringGet.first_text l w) (StringGet.second_text r w)
    · cases read
  · cases read

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringGet.empty
#print axioms JsProof.JSCert.Source.StringGet.token
#print axioms JsProof.JSCert.Source.StringGet.scan_text
#print axioms JsProof.JSCert.Source.StringGet.first_text
#print axioms JsProof.JSCert.Source.StringGet.second_text
#print axioms JsProof.JSCert.Source.StringGet.lex_text
