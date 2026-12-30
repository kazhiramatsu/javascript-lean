import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";

const plans=[
  {profile:"stringBraced",
    path:"test/staging/sm/String/unicode-braced.js",
    digest:"8c53e10a53448a4026e721b49cb35775c399f010e32d2a53b35deac116124722",
    manifest:"955fd434631558e61edde02c42856dab45c1153845d3ca88b0fd62c9169731c9",
    same:26, arrays:0, constructors:0,
  },
  {profile:"regExpBraced",
    path:"test/staging/sm/RegExp/unicode-braced.js",
    digest:"2b147b9784c0818c30aebf65af02898dd5adb330a87d0097deb09564a53e8d75",
    manifest:"c7f4d79226cf81ca38792dcfdbc8fe9b2f994f020ee03115fb76eff754e575ed",
    same:9, arrays:40, constructors:9,
  },
  {profile:"regExpBraced",
    path:"test/staging/sm/RegExp/unicode-class-braced.js",
    digest:"5499704c0db7568909ce1d55e2d8f2d18b9e18fdf6f4d6eff7be271116d3a8c8",
    manifest:"9d6cdf3d2aae7af88d3caba71c6bec7071372bab9d699d98efbfe5c30b669d77",
    same:25, arrays:55, constructors:6,
  },
];
export const bracedProfile=profile=>plans.some(plan=>plan.profile===profile);
export const bracedSite=path=>plans.some(plan=>plan.path===path);
function select(row,profile) {
  const plan=plans.find(p=>p.path===row.path && p.profile===profile);
  assert.ok(plan,row.path);
  return plan;
}
export function bracedMetadata(row,profile) {
  const {path,digest,arrays}=select(row,profile);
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
  const {path,digest,manifest,arrays}=select(row,profile);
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
  const {path,same,arrays,constructors}=select(row,profile);
  assert.equal(row.path,path);
  requireBracedPower(ctx,path);
  const counts={sameValue:0,compareArray:0,throws:0};
  let powers=0, created=0, padded=0;
  if (constructors) {
    const inClass=path.endsWith("/unicode-class-braced.js");
    const prefix=inClass?"[\\u{":"\\u{", suffix=inClass?"1234}]":"1234}";
    ctx.RegExp=new Proxy(new Script("RegExp").runInContext(ctx,{timeout:1000}),{
      construct(fn,args,target) {
        ++created;
        assert.equal(args.length,2,path);
        const [source,flags]=args;
        assert.equal(flags,"u",path);
        assert.equal(typeof source,"string",path);
        if (source.length>width) {
          ++padded;
          assert.equal(source.length,prefix.length+width+suffix.length,path);
          assert.ok(source.startsWith(prefix)&&source.endsWith(suffix),path);
          for (let n=0;n<width;n+=block.length)
            assert.ok(source.startsWith(block,n+prefix.length),path);
        }
        return Reflect.construct(fn,args,target);
      }
    });
  }
  ctx.Math.pow=new Proxy(ctx.Math.pow,{
    apply(fn,self,args) {
      assert.deepEqual([...args],[2,exponent],path);
      ++powers;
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
  assert.equal(created,constructors,path);
  assert.equal(padded,constructors?1:0,path);
  assert.equal(powers,1+padded,path);
  assert.deepEqual(counts,{sameValue:same,compareArray:arrays,throws:15},path);
}
