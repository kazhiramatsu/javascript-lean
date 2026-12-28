import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";

import { expectData } from "./annex-eval-common.mjs";

import { Script } from "node:vm";
import { pinned, select } from "./function-checked.mjs";
import { frozenTemplate, identity } from "./template-object.mjs";

const cases = new Map([
  ["test/language/expressions/tagged-template/cache-same-site-top-level.js",{"sha256":"3cc205a5b91ba93a7d4e2b9da0e60982135093dc90cdd2ada8026a36b534d4b6","kind":"top","probes":2,"profile":"templateCacheLoop","dynamic":false}],
  ["test/language/expressions/tagged-template/cache-eval-inner-function.js",{"sha256":"16925bb7e47b1fcdca0e7f66bd7175756f39e3cc452da19bd3d454bb6b1db949","kind":"inner","probes":3,"profile":"templateCacheEval","dynamic":true}],
]);


const profiles = new Map(["templateCacheLoop","templateCacheEval"].map(profile =>
  [profile,{flags:[],modes:["sloppy","strict"]}]));
const {verifyEval,permitsEval,requireSource,trace} = pinned(cases,profiles);
export {verifyEval,permitsEval};

function readArray(ctx,label,proto,dynamic) {
  const values = new Script(dynamic ? "objs" : "templates").runInContext(ctx,{timeout:1000});
  assert.ok(Array.isArray(values),label);
  assert.equal(Object.getPrototypeOf(values),proto,label);
  const size = dynamic ? 4 : 2;
  expectData(label,values,"length",size,true,false,false);
  for (let j=0;j<size;j++) {
    expectData(label,values,String(j),values[j],true,true,true);
    frozenTemplate(label,proto,values[j],dynamic ? ["","",""] : ["head","tail"]);
  }
  identity(label,values[0],values[1],true);
  if (dynamic) {
    identity(label,values[1],values[2],false);
    identity(label,values[2],values[3],true);
  }
  return values;
}

function watch(ctx,label,dynamic) {
  const proto = ctx.Array.prototype;
  const log = [];
  proto.push = new Proxy(proto.push,{apply(fn,receiver,args) {
    if (args.length !== 1 || !Array.isArray(args[0]) || !Object.hasOwn(args[0],"raw"))
      return Reflect.apply(fn,receiver,args);
    assert.equal(Object.getPrototypeOf(receiver),proto,label);
    const i = log.length;
    assert.equal(receiver.length,i,label);
    assert.equal(Object.hasOwn(receiver,String(i)),false,label);
    const result = Reflect.apply(fn,receiver,args);
    assert.equal(result,i+1,label);
    assert.equal(receiver.length,result,label);
    assert.equal(receiver[i],args[0],label);
    log.push([receiver,args[0]]);
    return result;
  }});
  return result => {
    assert.equal(result,undefined,label);
    const array = readArray(ctx,label,proto,dynamic);
    assert.equal(log.length,array.length,label);
    for (let i=0;i<log.length;i++) {
      assert.equal(log[i][0],array,label);
      assert.equal(log[i][1],array[i],label);
    }
  };
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const label = row.path + " [" + mode + "]";
  const proto = ctx.Array.prototype, fp = ctx.Function.prototype;
  const push = proto.push, originalEval = ctx.eval;
  const clean = noFailure(ctx,label);
  const dynamic = spec.dynamic;
  const log = [];
  for (const name of ["sameValue","notSameValue"]) {
    ctx.assert[name] = new Proxy(ctx.assert[name],{apply(fn,self,args) {
      assert.equal(self,ctx.assert,label);
      const i = log.length;
      assert.ok(i < spec.probes,label);
      assert.equal(name,dynamic && i===1 ? "notSameValue" : "sameValue",label);
      assert.equal(args.length,!dynamic && i===1 ? 3 : 2,label);
      const answer = Reflect.apply(fn,self,args);
      assert.equal(answer,undefined,label);
      log.push([...args]);
      return answer;
    }});
  }
  return result => {
    assert.equal(result,undefined,label);
    clean();
    assert.equal(ctx.eval,originalEval,label);
    assert.equal(proto.push,push,label);
    assert.equal(log.length,spec.probes,label);
    assert.equal(Object.getPrototypeOf(ctx.tag),fp,label);
    expectData(label,ctx,"tag",ctx.tag,true,true,false);
    expectData(label,ctx.tag,"name","tag",false,false,true);
    expectData(label,ctx.tag,"length",1,false,false,true);
    for (const name of ["templates","objs","a","b","i"]) assert.equal(name in ctx,false,label);
    const values = readArray(ctx,label,proto,dynamic);
    if (dynamic) {
      for (let i=0;i<3;i++) {
        assert.equal(log[i][0],values[i],label);
        assert.equal(log[i][1],values[i+1],label);
      }
    } else {
      assert.equal(log[0][0],2,label);
      assert.equal(log[0][1],2,label);
      assert.equal(log[1][0],values[0],label);
      assert.equal(log[1][1],values[1],label);
      assert.equal(log[1][2],"The realm's template cache is for source code locations in a top-level script",label);
      assert.equal(new Script("a").runInContext(ctx,{timeout:1000}),1,label);
    }
    trace(row,mode,spec,source,other => watch(other,label,dynamic));
  };
}

export const templateCacheLoop = makeObserver(select(cases,"templateCacheLoop"),monitor);
export const templateCacheEval = makeObserver(select(cases,"templateCacheEval"),monitor);
