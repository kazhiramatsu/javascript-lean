import Test262RegExpCharacterClasses
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCharacterClasses.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpCharacterClasses.lexAll s | none
  let c ← RegExpCharacterClasses.parse ts
  return RegExpCharacterClasses.check c

theorem line_terminators : checked r#"const entry=buildString({loneCodePoints:[10,0xFEFF],ranges:[[0x2028,0x2029]]}); const one=/^\s+$/; const two=/^\s+$/u; const three=/^\s+$/v; const set=[one,two,three]; const log=[]; for(const re of set){ if(!re.test(entry)){ for(const ch of entry){ if(!re.test(ch)){ log.push("0x"+ch.codePointAt(0).toString(16)); } } } } assert.sameValue(log.length,0,"mismatch "+log.join(","));"# = some true := by kernel_rfl
theorem astral_word : checked r#"const entry=buildString({loneCodePoints:[0x10301],ranges:[[0x10fffe,0x10ffff]]}); const one=/^\W+$/; const two=/^\W+$/u; const three=/^\W+$/v; const set=[one,two,three]; const log=[]; for(const re of set){ if(!re.test(entry)){ for(const ch of entry){ if(!re.test(ch)){ log.push("0x"+ch.codePointAt(0).toString(16)); } } } } assert.sameValue(log.length,0,"mismatch "+log.join(","));"# = some true := by kernel_rfl
theorem surrogate_order : checked r#"const entry=buildString({loneCodePoints:[0xDC00],ranges:[[0xDBFE,0xDBFF]]}); const one=/\d/; const two=/\d/u; const three=/\d/v; const set=[one,two,three]; const log=[]; for(const re of set){ if(re.test(entry)){ for(const ch of entry){ if(re.test(ch)){ log.push("0x"+ch.codePointAt(0).toString(16)); } } } } assert.sameValue(log.length,0,"mismatch "+log.join(","));"# = some true := by kernel_rfl
theorem uppercase_digit : checked r#"const entry=buildString({loneCodePoints:[57],ranges:[[48,49]]}); const one=/\D/; const two=/\D/u; const three=/\D/v; const set=[one,two,three]; const log=[]; for(const re of set){ if(re.test(entry)){ for(const ch of entry){ if(re.test(ch)){ log.push("0x"+ch.codePointAt(0).toString(16)); } } } } assert.sameValue(log.length,0,"mismatch "+log.join(","));"# = some true := by kernel_rfl
theorem underscore : checked r#"const entry=buildString({loneCodePoints:[95],ranges:[[65,69]]}); const one=/^\w+$/; const two=/^\w+$/u; const three=/^\w+$/v; const set=[one,two,three]; const log=[]; for(const re of set){ if(!re.test(entry)){ for(const ch of entry){ if(!re.test(ch)){ log.push("0x"+ch.codePointAt(0).toString(16)); } } } } assert.sameValue(log.length,0,"mismatch "+log.join(","));"# = some true := by kernel_rfl
theorem space_exclusion : checked r#"const entry=buildString({loneCodePoints:[0x3000],ranges:[[9,11]]}); const one=/\S/; const two=/\S/u; const three=/\S/v; const set=[one,two,three]; const log=[]; for(const re of set){ if(re.test(entry)){ for(const ch of entry){ if(re.test(ch)){ log.push("0x"+ch.codePointAt(0).toString(16)); } } } } assert.sameValue(log.length,0,"mismatch "+log.join(","));"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpCharacterClasses.Ordinary.line_terminators
#print axioms JsProof.Test262.RegExpCharacterClasses.Ordinary.astral_word
#print axioms JsProof.Test262.RegExpCharacterClasses.Ordinary.surrogate_order
#print axioms JsProof.Test262.RegExpCharacterClasses.Ordinary.uppercase_digit
#print axioms JsProof.Test262.RegExpCharacterClasses.Ordinary.underscore
#print axioms JsProof.Test262.RegExpCharacterClasses.Ordinary.space_exclusion

end JsProof.Test262.RegExpCharacterClasses.Ordinary
