import assert from "node:assert/strict";
import { pinned } from "./function-checked.mjs";
import { bindings, makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/AsyncGenerators/for-await-bad-syntax.js",{"sha256":"210c3c6b1d4414e0412bc9362e9752edbd9c7d4861ae5e1e281b8f443fd6dcf9","kind":"forAwait","probes":171,"profile":"smGeneratedSloppy","dynamic":true}],
  ["test/staging/sm/async-functions/async-property-name-error.js",{"sha256":"c072e7f54274cdb6de8e66c0d9505a94a60d640cfbd238db3acaa097eee03bda","kind":"method","probes":48,"profile":"smGenerated","dynamic":true}],
  ["test/staging/sm/async-functions/no-expression-closure.js",{"sha256":"87d87ff4be4608bf1411a095e7f68dc2a04c979a6711bf0af74d50247971700d","kind":"closures","probes":9,"profile":"smGenerated","dynamic":true}],
]);

const permitted=pinned(cases,new Map([
  ["smGenerated",{flags:[],modes:["sloppy","strict"]}],
  ["smGeneratedSloppy",{flags:["noStrict"],modes:["sloppy"]}]
]));
export const permitsEval=(row,profile)=>row.features?.length===0 && permitted.permitsEval(row,profile);
export function verifyEval(row,profile,harness) {
  if (profile!=="smGenerated" && profile!=="smGeneratedSloppy") return false;
  assert.deepEqual(row.features,[],row.path);
  return permitted.verifyEval(row,profile,harness);
}
import { Script } from "node:vm";
import { traceSyntaxErrors } from "./sm-eval-syntax.mjs";

function labels(spec) {
  const inputs=[];
  switch(spec.kind) {
    case "closures":
      inputs.push("async function f() 0","void async function() 0","void async function f() 0");
      break;
    case "method":
      inputs.push("({async async: 0})","({async async})","({async async, })","({async async = 0} = {})");
      for (const keyword of ["var","let","const"]) {
        for (const edge of [": a","",", "," = 0"]) {
          inputs.push(keyword+" {async async"+edge+"} = {}");
        }
      }
      break;
    case "forAwait":
      inputs.push("for await (;;) ;");
      for (const decl of ["","var","let","const"]) {
        for (const head of ["a","a = 0","a, b","[a]","[a] = 0","{a}","{a} = 0"]) {
          const begin="for await ("+decl+" "+head;
          inputs.push(begin+" ;;) ;",begin+" in null) ;");
        }
      }
      break;
    default: assert.fail("unknown syntax group");
  }
  const generator=spec.kind==="forAwait";
  const title=generator?"AsyncGenerator:":"Function:";
  const out=inputs.flatMap(code=>{
    const script=generator?"async function* f() { "+code+" }":code;
    return [title+code,"eval:"+script,"indirect eval:"+script];
  });
  assert.equal(out.length,spec.probes);
  return out;
}

function check(ctx,row,spec) {
  const {path}=row;
  const initialEval=ctx.eval;
  const constructor=ctx.Function;
  const names=["decl","head","f","ieval","code","functionCode","AsyncGenerator"];
  for (const key of names) assert.equal(key in ctx,false,path);
  const vars=new Map();
  if (spec.kind==="forAwait") {
    const gen=new Script("(async function*(){}).constructor").runInContext(ctx,{timeout:1000});
    vars.set("decl","const");
    vars.set("head","{a} = 0");
    vars.set("AsyncGenerator",gen);
  }
  return result=>{
    assert.equal(result,undefined,path);
    assert.equal(ctx.eval,initialEval,path);
    assert.equal(ctx.Function,constructor,path);
    assert.equal(typeof ctx.assertSyntaxError,"function",path);
    assert.equal(ctx.assertSyntaxError.length,1,path);
    bindings(ctx,path,names,vars);
  };
}

function prepare(ctx,row,mode,spec,source) {
  permitted.requireSource(row,spec,source);
  assert.ok(permitsEval(row,spec.profile),row.path);
  const finish=check(ctx,row,spec);
  return result=>{
    finish(result);
    permitted.trace(row,mode,spec,source,fresh=>{
      const done=check(fresh,row,spec);
      const verify=traceSyntaxErrors(fresh,row.path,labels(spec));
      return answer=>{done(answer);verify();};
    });
  };
}

const pick=profile=>makeObserver(new Map([...cases].filter(([,spec])=>spec.profile===profile)),prepare);
export const smGenerated=pick("smGenerated");
export const smGeneratedSloppy=pick("smGeneratedSloppy");
