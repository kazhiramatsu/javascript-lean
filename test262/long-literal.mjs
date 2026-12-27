// A source cut is a proposal. Lean checks each byte, reconstructs both
// occurrences of the literal, and parses the two complete token streams.
import assert from "node:assert/strict";

export function literalReplay(template,id,body,save) {
  assert.match(id,/^Case[0-9]+$/);
  const [front,payload,middle,copy,...after] = body.split("'");
  assert.ok(after.length > 0 && payload === copy && payload.length > 0, "expected a repeated literal");
  assert.doesNotMatch(payload,/[\r\n\\\u0080-\uffff]/, "expected plain ASCII");
  const chunks = [];
  for (let i = 0; i < payload.length; i += 512) chunks.push(payload.slice(i,i+512));
  assert.ok(chunks.length <= 256, "too many literal checkpoints");
  save(id+".front",front);
  save(id+".middle",middle);
  save(id+".suffix",after.join("'"));
  const definitions = chunks.map((part,i) => {
    save(id+".piece"+i,part);
    return 'def piece'+i+' := include_str "Case0.piece'+i+'"\n'+
      "theorem clean"+i+" : Plain piece"+i+" := by unfold Plain; kernel_rfl";
  });
  // No source text is interpolated into Lean syntax.
  const term = chunks.map((_,i) => "piece"+i).reduceRight((right,left) => left+" ++ ("+right+")");
  const proof = chunks.map((_,i) => "clean"+i)
    .reduceRight((right,left) => "BinaryScript.LongLiteral.append "+left+" ("+right+")");
  return template.replace("LITERAL_PIECES",definitions.join("\n"))
    .replace("LITERAL_BODY",term).replace("LITERAL_PROOF",proof);
}
