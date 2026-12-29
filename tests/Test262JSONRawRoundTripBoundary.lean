import Test262JSONRawRoundTrip
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONRawRoundTrip.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := JSONRawRoundTrip.lexAll s | return false
  return (JSONRawRoundTrip.parse ts).isSome

theorem excluded_number_cast : admitted r#"const n=BigInt(Number.MAX_SAFE_INTEGER)+4n;const rx=(u,x,{source})=>typeof x==='number'&&x%1===0?BigInt(x):x;const result=JSON.parse(String(n),rx);assert.sameValue(result,n);const enc=(k,v)=>typeof v==='bigint'?JSON.rawJSON(v):v;const out=JSON.stringify({n},enc);assert.sameValue(out,'{"n":9007199254740995}');"# = false := by kernel_rfl
theorem excluded_override : admitted r#"const n=BigInt(Number.MAX_SAFE_INTEGER)+4n;const rx=(u,x,{source})=>typeof x==='number'&&x%1===0?BigInt(source):x;const rx=JSON.parse(String(n),rx);assert.sameValue(result,n);const enc=(k,v)=>typeof v==='bigint'?JSON.rawJSON(v):v;const out=JSON.stringify({n},enc);assert.sameValue(out,'{"n":9007199254740995}');"# = false := by kernel_rfl
theorem excluded_parameter : admitted r#"const n=BigInt(Number.MAX_SAFE_INTEGER)+4n;const rx=(source,x,{source})=>typeof x==='number'&&x%1===0?BigInt(source):x;const result=JSON.parse(String(n),rx);assert.sameValue(result,n);const enc=(k,v)=>typeof v==='bigint'?JSON.rawJSON(v):v;const out=JSON.stringify({n},enc);assert.sameValue(out,'{"n":9007199254740995}');"# = false := by kernel_rfl
theorem excluded_unexpected : admitted r#"const n=BigInt(Number.MAX_SAFE_INTEGER)+4n;const rx=(u,x,{source})=>typeof x==='number'&&x%1===0?BigInt(source):x;const result=JSON.parse(String(n),rx);assert.sameValue(result,n);const enc=(k,v)=>typeof v==='bigint'?JSON.rawJSON(v):v;const out=JSON.stringify({n},enc);assert.sameValue(out,'{"n":9007199254740995}');fail();"# = false := by kernel_rfl
theorem excluded_arrow : admitted r#"const n=BigInt(Number.MAX_SAFE_INTEGER)+4n;const rx=(u,x,{source})
=>typeof x==='number'&&x%1===0?BigInt(source):x;const result=JSON.parse(String(n),rx);assert.sameValue(result,n);const enc=(k,v)=>typeof v==='bigint'?JSON.rawJSON(v):v;const out=JSON.stringify({n},enc);assert.sameValue(out,'{"n":9007199254740995}');"# = false := by kernel_rfl
theorem excluded_predicate : admitted r#"const n=BigInt(Number.MAX_SAFE_INTEGER)+4n;const rx=(u,x,{source})=>typeof x==='number'&&x%2===0?BigInt(source):x;const result=JSON.parse(String(n),rx);assert.sameValue(result,n);const enc=(k,v)=>typeof v==='bigint'?JSON.rawJSON(v):v;const out=JSON.stringify({n},enc);assert.sameValue(out,'{"n":9007199254740995}');"# = false := by kernel_rfl
theorem excluded_wrong_name : admitted r#"const n=BigInt(Number.MAX_SAFE_INTEGER)+4n;const rx=(u,x,{source})=>typeof x==='number'&&x%1===0?BigInt(source):x;const result=JSON.parse(String(n),rx);assert.sameValue(result,n);const enc=(k,v)=>typeof v==='bigint'?JSON.rawJSON(v):v;const out=JSON.stringify({result},enc);assert.sameValue(out,'{"n":9007199254740995}');"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"const JSON=BigInt(Number.MAX_SAFE_INTEGER)+0n;const rx=(u,x,{source})=>typeof x==='number'&&x%1===0?BigInt(source):x;const result=JSON.parse(String(JSON),rx);assert.sameValue(result,JSON);const enc=(k,v)=>typeof v==='bigint'?JSON.rawJSON(v):v;const out=JSON.stringify({JSON},enc);assert.sameValue(out,'{"JSON":9007199254740991}');"# = false := by kernel_rfl

#print axioms JsProof.Test262.JSONRawRoundTrip.Boundary.excluded_number_cast
#print axioms JsProof.Test262.JSONRawRoundTrip.Boundary.excluded_override
#print axioms JsProof.Test262.JSONRawRoundTrip.Boundary.excluded_parameter
#print axioms JsProof.Test262.JSONRawRoundTrip.Boundary.excluded_unexpected
#print axioms JsProof.Test262.JSONRawRoundTrip.Boundary.excluded_arrow
#print axioms JsProof.Test262.JSONRawRoundTrip.Boundary.excluded_predicate
#print axioms JsProof.Test262.JSONRawRoundTrip.Boundary.excluded_wrong_name
#print axioms JsProof.Test262.JSONRawRoundTrip.Boundary.excluded_shadow

end JsProof.Test262.JSONRawRoundTrip.Boundary
