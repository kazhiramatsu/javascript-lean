import Test262JSONRawRoundTrip
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONRawRoundTrip.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONRawRoundTrip.lexAll s | none
  let c ← JSONRawRoundTrip.parse ts
  return JSONRawRoundTrip.check c

theorem rounded_output : checked r#"const n=BigInt(Number.MAX_SAFE_INTEGER)+4n;const rx=(u,x,{source})=>typeof x==='number'&&x%1===0?BigInt(source):x;const result=JSON.parse(String(n),rx);assert.sameValue(result,n);const enc=(k,v)=>typeof v==='bigint'?JSON.rawJSON(v):v;const out=JSON.stringify({n},enc);assert.sameValue(out,'{"n":9007199254740996}');"# = some false := by kernel_rfl
theorem quoted : checked r#"const s=BigInt(Number.MAX_SAFE_INTEGER)+0n;const rx=(u,x,{source})=>typeof x==='number'&&x%1===0?BigInt(source):x;const result=JSON.parse(String(s),rx);assert.sameValue(result,s);const enc=(k,v)=>typeof v==='bigint'?JSON.rawJSON(v):v;const out=JSON.stringify({s},enc);assert.sameValue(out,'{"s":"9007199254740991"}');"# = some false := by kernel_rfl

#print axioms JsProof.Test262.JSONRawRoundTrip.Wrong.rounded_output
#print axioms JsProof.Test262.JSONRawRoundTrip.Wrong.quoted

end JsProof.Test262.JSONRawRoundTrip.Wrong
