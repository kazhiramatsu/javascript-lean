import SourceFacts

set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Values.SourceFactsTests

open Source

private def source : String :=
  "function f(x){return \"😀\";}\r\nexport function g(z){return z?.[7];}"

private def privateString : Decl :=
  ⟨"f", 0, false, "x", .leaf (.lit (.text [55357, 56832]))⟩

private def publicRead : Decl :=
  ⟨"g", 31, true, "z", .leaf (.unit true 7)⟩

private theorem parsed : parseAll source = .ok [privateString, publicRead] := by rfl

example : ([privateString, publicRead].map Decl.name).Nodup :=
  (parseAll_sound parsed).unique

example : publicRead.offset < source.utf8ByteSize :=
  ((parseAll_sound parsed).anchored _ (.tail _ (.head _))).inBounds

example : Text.Valid [55357, 56832] ∧ [55357, 56832].length ≤ source.utf8ByteSize :=
  (parseAll_sound parsed).literals (d := privateString) (.head _)

theorem bothBodies (d : Decl) (mem : d ∈ [privateString, publicRead]) (x : Datum)
    (o : Output Datum) :
    Exec (concrete x) d.body o ↔
      ((symbolic x.shape).eval d.body).map (Projection.apply x) = o :=
  parseAll_exec parsed (by decide) mem x o

-- On a short string, the machine deliberately leaves the getter unresolved.
example : Exec (concrete (.text [97])) publicRead.body (.prototype (.index 7)) :=
  (bothBodies publicRead (.tail _ (.head _)) _ _).mpr rfl

-- The same optional read of null returns undefined without a property lookup.
example : Exec (concrete .null) publicRead.body (.ret .undef false true) :=
  (bothBodies publicRead (.tail _ (.head _)) _ _).mpr rfl

end JsProof.Values.SourceFactsTests

#print axioms JsProof.Values.SourceFactsTests.bothBodies
