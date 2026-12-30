import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";

const profiles=new Map([
  ["stringBraced",{
    path:"test/staging/sm/String/unicode-braced.js",
    digest:"8c53e10a53448a4026e721b49cb35775c399f010e32d2a53b35deac116124722",
    manifest:"955fd434631558e61edde02c42856dab45c1153845d3ca88b0fd62c9169731c9",
    same:26, arrays:0,
  }],
]);
export const bracedProfile=profile=>profiles.has(profile);
export const bracedSite=path=>[...profiles.values()].some(plan=>plan.path===path);
export function bracedMetadata(row,profile) {
  const plan=profiles.get(profile);
  assert.ok(plan,row.path);
  const {path,digest,arrays}=plan;
  assert.equal(row.path,path);
  assert.equal(row.sha256,digest,path);
  const includes=arrays?["compareArray.js"]:[];
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],includes,["assert.js","sta.js",...includes],["sloppy","strict"]],path);
}

// Recreate the source manifest with bounded memory. Hash the repeated
// digits in chunks. The script itself must evaluate the whole string.
const exponent=24, width=2**exponent, block="0".repeat(65536);
const substitution='$'+'{"0".repeat(Math.pow(2, 24)) + "1234"}';
export function bracedInputs(row,profile,source,harness) {
  bracedMetadata(row,profile);
  const {path,digest,manifest,arrays}=profiles.get(profile);
  assert.equal(sha256(source),digest,path);
  if (arrays) assert.equal(sha256(harness.get("compareArray.js")),
    "3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d",path);
  const entries=[];
  for (const [index,line] of source.split("\n").entries()) {
    if (!/\beval\b/.test(line)) continue;
    const m=/\beval\(\x60([^\x60]*)\x60\)/.exec(line);
    assert.ok(m,path);
    const template=m[1];
    assert.equal(template.split("\\\\u{").length,2,path);
    const fields=template.replace("\\\\u{","\\u{").split(substitution);
    const padded=entries.length===0;
    assert.equal(fields.length,padded?2:1,path);
    const [left,tail]=fields;
    const right=padded?"1234"+tail:"", zeros=padded?width:0;
    const length=left.length+zeros+right.length;
    const hasher=createHash("sha256").update(left);
    for (let n=0;n<zeros;n+=block.length) hasher.update(block);
    entries.push({line:index+1,template,left,zeros,right,length,sha256:hasher.update(right).digest("hex")});
  }
  assert.equal(entries.length,16,path);
  assert.equal(sha256(JSON.stringify(entries,null,2)+"\n"),manifest,path);
}

export function requireBracedPower(ctx,path) {
  assert.equal(new Script("Math.pow(2,24)").runInContext(ctx,{timeout:1000}),width,path);
}

export function traceBraced(ctx,script,row,profile) {
  const {path,same,arrays}=profiles.get(profile);
  assert.equal(row.path,path);
  requireBracedPower(ctx,path);
  const counts={sameValue:0,compareArray:0,throws:0};
  let powers=0;
  ctx.Math.pow=new Proxy(ctx.Math.pow,{
    apply(fn,self,args) {
      assert.deepEqual([...args],[2,exponent],path);
      assert.equal(++powers,1,path);
      const n=Reflect.apply(fn,self,args);
      assert.equal(n,width,path);
      return n;
    },
  });
  for (const key of Object.keys(counts)) {
    if (key==="compareArray" && !arrays) continue;
    ctx.assert[key]=new Proxy(ctx.assert[key],{
      apply(fn,self,args) {
        if (key==="throws") {
          assert.equal(args[0],ctx.SyntaxError,path);
          assert.equal(typeof args[1],"function",path);
        }
        const result=Reflect.apply(fn,self,args);
        ++counts[key];
        return result;
      },
    });
  }
  assert.equal(script.runInContext(ctx,{timeout:2200}),undefined,path);
  assert.equal(powers,1,path);
  assert.deepEqual(counts,{sameValue:same,compareArray:arrays,throws:15},path);
}
