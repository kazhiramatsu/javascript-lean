import Test262RegExpCharacterClasses
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCharacterClasses.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpCharacterClasses.lexAll s | none
  let c ← RegExpCharacterClasses.parse ts
  return RegExpCharacterClasses.check c

theorem missing_digit : checked r#"const entry=buildString({loneCodePoints:[65],ranges:[[49,50]]}); const one=/^\d+$/; const two=/^\d+$/u; const three=/^\d+$/v; const set=[one,two,three]; const log=[]; for(const re of set){ if(!re.test(entry)){ for(const ch of entry){ if(!re.test(ch)){ log.push("0x"+ch.codePointAt(0).toString(16)); } } } } assert.sameValue(log.length,0,"mismatch "+log.join(","));"# = some false := by kernel_rfl
theorem wrong_count : checked r#"const entry=buildString({loneCodePoints:[97],ranges:[[48,52]]}); const one=/\W/; const two=/\W/u; const three=/\W/v; const set=[one,two,three]; const log=[]; for(const re of set){ if(re.test(entry)){ for(const ch of entry){ if(re.test(ch)){ log.push("0x"+ch.codePointAt(0).toString(16)); } } } } assert.sameValue(log.length,1,"mismatch "+log.join(","));"# = some false := by kernel_rfl
theorem tab_in_range : checked r#"const entry=buildString({loneCodePoints:[33],ranges:[[8,10]]}); const one=/\s/; const two=/\s/u; const three=/\s/v; const set=[one,two,three]; const log=[]; for(const re of set){ if(re.test(entry)){ for(const ch of entry){ if(re.test(ch)){ log.push("0x"+ch.codePointAt(0).toString(16)); } } } } assert.sameValue(log.length,0,"mismatch "+log.join(","));"# = some false := by kernel_rfl
theorem underscore_in_range : checked r#"const entry=buildString({loneCodePoints:[0x2000],ranges:[[94,96]]}); const one=/\w/; const two=/\w/u; const three=/\w/v; const set=[one,two,three]; const log=[]; for(const re of set){ if(re.test(entry)){ for(const ch of entry){ if(re.test(ch)){ log.push("0x"+ch.codePointAt(0).toString(16)); } } } } assert.sameValue(log.length,0,"mismatch "+log.join(","));"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpCharacterClasses.Wrong.missing_digit
#print axioms JsProof.Test262.RegExpCharacterClasses.Wrong.wrong_count
#print axioms JsProof.Test262.RegExpCharacterClasses.Wrong.tab_in_range
#print axioms JsProof.Test262.RegExpCharacterClasses.Wrong.underscore_in_range

end JsProof.Test262.RegExpCharacterClasses.Wrong
