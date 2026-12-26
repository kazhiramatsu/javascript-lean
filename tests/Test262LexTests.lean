import Test262LexFacts

set_option backward.match.sparseCases false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace JsProof.Test262.Lex.Tests

private def kinds (s : String) : Option (List Kind) :=
  match lexAll s with
  | .ok ts => some (ts.map Token.kind)
  | .error _ => none

private def rejected (s : String) := (kinds s).isNone

theorem fractions :
    kinds "6.75 0.000001 -0.000001 11e-1 1.1 1e10 10.10" =
    some [.fraction 675 (-2),.fraction 1 (-6),.sign true,.fraction 1 (-6),
      .fraction 11 (-1),.fraction 11 (-1),.fraction 1 10,.fraction 1010 (-2)] := by rfl

theorem exponent_forms :
    kinds "1. 1.e+2 1.50E-02 .5 .05E3 0e000 0.0E+00" =
    some [.fraction 1 0,.fraction 1 2,.fraction 150 (-4),.fraction 5 (-1),
      .fraction 5 1,.fraction 0 0,.fraction 0 (-1)] := by rfl

theorem fuses_no_identifiers :
    kinds "a1e9,a0e-1,N$2,x?.y,1..toString,1.2.name,1e3.x" =
    some [.word "a1e9",.comma,.word "a0e",.sign true,.decimal 1,.comma,.word "N$2",.comma,
      .word "x",.optional,.word "y",.comma,.fraction 1 0,.dot,.word "toString",.comma,
      .fraction 12 (-1),.dot,.word "name",.comma,.fraction 1 3,.dot,.word "x"] := by rfl

-- Optional chaining has a lookahead restriction on decimal digits.
theorem question_decimal :
    lexAll "a?.5:b" = .ok [⟨.word "a",0,false⟩,⟨.question,1,false⟩,
      ⟨.fraction 5 (-1),2,false⟩,⟨.colon,4,false⟩,⟨.word "b",5,false⟩] := by rfl

theorem bytes_and_lines :
    lexAll "'😀1.0';\r\n.5;" = .ok [⟨.text [55357,56832,49,46,48],0,false⟩,
      ⟨.semi,9,false⟩,⟨.fraction 5 (-1),12,true⟩,⟨.semi,14,false⟩] := by rfl

theorem quotes :
    kinds "'a\\'1.5',\"1e-3\",1e-3,'\\x31.2'" =
    some [.text [97,39,49,46,53],.comma,.text [49,101,45,51],.comma,
      .fraction 1 (-3),.comma,.text [49,46,50]] := by rfl

theorem full_assert :
    kinds "assert.sameValue(Number.isInteger(6.75), false, '6.75');" =
    some [.word "assert",.dot,.word "sameValue",.lp,.word "Number",.dot,.word "isInteger",
      .lp,.fraction 675 (-2),.rp,.comma,.word "false",.comma,.text [54,46,55,53],.rp,.semi] := by rfl

theorem existing_tokens :
    let s := "1n,0,+1,-2,Number.MAX_VALUE,a?.[1],x&&y||z,x??y,NaN"
    lexAll s = (Values.Source.lexAll s).map (List.map fromToken) := by rfl

theorem bad_integer :
    ["00","01","01.2","01e-3","00.0","00n","00.1e2","0x1","1_0","0b0"].all rejected = true := by rfl

theorem bad_suffix :
    ["1.2n","1e2n","0.0f","1.e2x","1.2_3",".5$",".25abc","1foo","0nfoo","1.0\\u0061",
      "1.toString","1.λ","1.e","1.0.2","1e3.2"].all rejected = true := by rfl

theorem bad_exponent :
    ["0e","0e+","0e-","1.E","1.2e--3",".1e_2","1e2e3","1e+ 1",".5e+foo"].all rejected = true := by rfl

theorem escaped_bad_input :
    ["'1.0","\"1e+2","'\\x.5'","'\\u.125'","1.0;/*2.0*/"].all rejected = true := by rfl

theorem reject_spoof :
    let slots : List Slot := [⟨2,42,-1⟩]
    let fails := fun ts => match restore slots ts with | .ok _ => false | .error _ => true
    fails [] && fails [⟨.decimal 0,2,false⟩] && fails [⟨.decimal 1,3,false⟩] &&
      fails [⟨.word "0",3,false⟩] && fails [⟨.decimal 0,4,false⟩] := by rfl

end JsProof.Test262.Lex.Tests

#print axioms JsProof.Test262.Lex.Kind
#print axioms JsProof.Test262.Lex.Token
#print axioms JsProof.Test262.Lex.Tokens
#print axioms JsProof.Test262.Lex.fromKind
#print axioms JsProof.Test262.Lex.fromToken
#print axioms JsProof.Test262.Lex.Slot
#print axioms JsProof.Test262.Lex.Slot.emit
#print axioms JsProof.Test262.Lex.prepare
#print axioms JsProof.Test262.Lex.restore
#print axioms JsProof.Test262.Lex.lexAll
#print axioms JsProof.Test262.Lex.Tests.fractions
#print axioms JsProof.Test262.Lex.Tests.exponent_forms
#print axioms JsProof.Test262.Lex.Tests.fuses_no_identifiers
#print axioms JsProof.Test262.Lex.Tests.question_decimal
#print axioms JsProof.Test262.Lex.Tests.bytes_and_lines
#print axioms JsProof.Test262.Lex.Tests.quotes
#print axioms JsProof.Test262.Lex.Tests.full_assert
#print axioms JsProof.Test262.Lex.Tests.existing_tokens
#print axioms JsProof.Test262.Lex.Tests.bad_integer
#print axioms JsProof.Test262.Lex.Tests.bad_suffix
#print axioms JsProof.Test262.Lex.Tests.bad_exponent
#print axioms JsProof.Test262.Lex.Tests.escaped_bad_input
#print axioms JsProof.Test262.Lex.Tests.reject_spoof
#print axioms JsProof.Test262.Lex.Restored
#print axioms JsProof.Test262.Lex.Restored.length
#print axioms JsProof.Test262.Lex.entry
#print axioms JsProof.Test262.Lex.entry_old
#print axioms JsProof.Test262.Lex.Restored.entries
#print axioms JsProof.Test262.Lex.restore_plain
#print axioms JsProof.Test262.Lex.restore_sound
#print axioms JsProof.Test262.Lex.lexAll_plain
#print axioms JsProof.Test262.Lex.lexAll_sound
