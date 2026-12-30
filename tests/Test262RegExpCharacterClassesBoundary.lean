import Test262RegExpCharacterClasses
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCharacterClasses.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpCharacterClasses.lexAll s | return false
  return (RegExpCharacterClasses.parse ts).isSome

theorem excluded_global_flag : admitted r#"const entry=buildString({loneCodePoints:[10,12],ranges:[[13,13]]}); const one=/^\s+$/; const two=/^\s+$/g; const three=/^\s+$/v; const set=[one,two,three]; const log=[]; for(const re of set){ if(!re.test(entry)){ for(const ch of entry){ if(!re.test(ch)){ log.push("0x"+ch.codePointAt(0).toString(16)); } } } } assert.sameValue(log.length,0,"mismatch "+log.join(","));"# = false := by kernel_rfl
theorem excluded_folding : admitted r#"const entry=buildString({loneCodePoints:[10,12],ranges:[[13,13]]}); const one=/^\s+$/; const two=/^\s+$/u; const three=/^\s+$/iv; const set=[one,two,three]; const log=[]; for(const re of set){ if(!re.test(entry)){ for(const ch of entry){ if(!re.test(ch)){ log.push("0x"+ch.codePointAt(0).toString(16)); } } } } assert.sameValue(log.length,0,"mismatch "+log.join(","));"# = false := by kernel_rfl
theorem excluded_mismatched : admitted r#"const entry=buildString({loneCodePoints:[10,12],ranges:[[13,13]]}); const one=/^\s+$/; const two=/^\s+$/v; const three=/^\s+$/v; const set=[one,two,three]; const log=[]; for(const re of set){ if(!re.test(entry)){ for(const ch of entry){ if(!re.test(ch)){ log.push("0x"+ch.codePointAt(0).toString(16)); } } } } assert.sameValue(log.length,0,"mismatch "+log.join(","));"# = false := by kernel_rfl
theorem excluded_maybe_empty : admitted r#"const entry=buildString({loneCodePoints:[10,12],ranges:[[13,13]]}); const one=/^\s*$/; const two=/^\s*$/u; const three=/^\s*$/v; const set=[one,two,three]; const log=[]; for(const re of set){ if(!re.test(entry)){ for(const ch of entry){ if(!re.test(ch)){ log.push("0x"+ch.codePointAt(0).toString(16)); } } } } assert.sameValue(log.length,0,"mismatch "+log.join(","));"# = false := by kernel_rfl
theorem excluded_reorder : admitted r#"const entry=buildString({loneCodePoints:[10,12],ranges:[[13,13]]}); const one=/^\s+$/; const two=/^\s+$/u; const three=/^\s+$/v; const set=[one,three,two]; const log=[]; for(const re of set){ if(!re.test(entry)){ for(const ch of entry){ if(!re.test(ch)){ log.push("0x"+ch.codePointAt(0).toString(16)); } } } } assert.sameValue(log.length,0,"mismatch "+log.join(","));"# = false := by kernel_rfl
theorem excluded_wrong_ref : admitted r#"const entry=buildString({loneCodePoints:[10,12],ranges:[[13,13]]}); const one=/^\s+$/; const two=/^\s+$/u; const three=/^\s+$/v; const set=[one,two,three]; const log=[]; for(const re of set){ if(!re.test(log)){ for(const ch of entry){ if(!re.test(ch)){ log.push("0x"+ch.codePointAt(0).toString(16)); } } } } assert.sameValue(log.length,0,"mismatch "+log.join(","));"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"const entry=buildString({loneCodePoints:[10,12],ranges:[[13,13]]}); const one=/^\s+$/; const two=/^\s+$/u; const three=/^\s+$/v; const set=[one,two,three]; const log=[]; for(const re of set){ if(!re.test(entry)){ for(const entry of entry){ if(!re.test(entry)){ log.push("0x"+entry.codePointAt(0).toString(16)); } } } } assert.sameValue(log.length,0,"mismatentry "+log.join(","));"# = false := by kernel_rfl
theorem excluded_inner_guard : admitted r#"const entry=buildString({loneCodePoints:[10,12],ranges:[[13,13]]}); const one=/^\s+$/; const two=/^\s+$/u; const three=/^\s+$/v; const set=[one,two,three]; const log=[]; for(const re of set){ if(!re.test(entry)){ for(const ch of entry){ if(re.test(ch)){ log.push("0x"+ch.codePointAt(0).toString(16)); } } } } assert.sameValue(log.length,0,"mismatch "+log.join(","));"# = false := by kernel_rfl
theorem excluded_array_hole : admitted r#"const entry=buildString({loneCodePoints:[10,,12],ranges:[[13,13]]}); const one=/^\s+$/; const two=/^\s+$/u; const three=/^\s+$/v; const set=[one,two,three]; const log=[]; for(const re of set){ if(!re.test(entry)){ for(const ch of entry){ if(!re.test(ch)){ log.push("0x"+ch.codePointAt(0).toString(16)); } } } } assert.sameValue(log.length,0,"mismatch "+log.join(","));"# = false := by kernel_rfl
theorem excluded_indirect : admitted r#"const entry=copy({loneCodePoints:[10,12],ranges:[[13,13]]}); const one=/^\s+$/; const two=/^\s+$/u; const three=/^\s+$/v; const set=[one,two,three]; const log=[]; for(const re of set){ if(!re.test(entry)){ for(const ch of entry){ if(!re.test(ch)){ log.push("0x"+ch.codePointAt(0).toString(16)); } } } } assert.sameValue(log.length,0,"mismatch "+log.join(","));"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"const entry=buildString({loneCodePoints:[10,12],ranges:[[13,13]]}); const one=/^\s+$/; const two=/^\s+$/u; const three=/^\s+$/v; const set=[one,two,three]; const log=[]; for(const re of set){ if(!re.test(entry)){ for(const ch of entry){ if(!re.test(ch)){ log.push("0x"+ch.codePointAt(0).toString(16)); } } } } assert.sameValue(log.length,0,"mismatch "+log.join(",")); log.push(1);"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpCharacterClasses.Boundary.excluded_global_flag
#print axioms JsProof.Test262.RegExpCharacterClasses.Boundary.excluded_folding
#print axioms JsProof.Test262.RegExpCharacterClasses.Boundary.excluded_mismatched
#print axioms JsProof.Test262.RegExpCharacterClasses.Boundary.excluded_maybe_empty
#print axioms JsProof.Test262.RegExpCharacterClasses.Boundary.excluded_reorder
#print axioms JsProof.Test262.RegExpCharacterClasses.Boundary.excluded_wrong_ref
#print axioms JsProof.Test262.RegExpCharacterClasses.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpCharacterClasses.Boundary.excluded_inner_guard
#print axioms JsProof.Test262.RegExpCharacterClasses.Boundary.excluded_array_hole
#print axioms JsProof.Test262.RegExpCharacterClasses.Boundary.excluded_indirect
#print axioms JsProof.Test262.RegExpCharacterClasses.Boundary.excluded_trailing

end JsProof.Test262.RegExpCharacterClasses.Boundary
