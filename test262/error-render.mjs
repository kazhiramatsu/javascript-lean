import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/Error/prototype/no-error-data.js",{"sha256":"4c32433b74278932955f6af9c35e61946db84737507e46c6306c14e78be52359","kind":"prototype","probes":1,"profile":"errorRender","values":[[null,null,"[object Object]"]]}],
  ["test/built-ins/Error/prototype/toString/15.11.4.4-10-1.js",{"sha256":"b0fd633884f9c0db34287e1e05b5aa6b975f0424bcefbb74cb423ab6a8c4b496","kind":"named","probes":1,"profile":"errorRender","values":[["ErrorName","ErrorMessage","ErrorName: ErrorMessage"]]}],
  ["test/built-ins/Error/prototype/toString/15.11.4.4-6-1.js",{"sha256":"b13bcb2c006f67e7a73f050a6a0c700c9bba6a2233dcbd4841ffc11f95073330","kind":"named","probes":1,"profile":"errorRender","values":[[null,null,"Error"]]}],
  ["test/built-ins/Error/prototype/toString/15.11.4.4-6-2.js",{"sha256":"05d96211c918d2370ea39b049c76bee5f46d53316527465caa7a42c355b7f4db","kind":"named","probes":1,"profile":"errorRender","values":[[null,"ErrorMessage","Error: ErrorMessage"]]}],
  ["test/built-ins/Error/prototype/toString/15.11.4.4-8-1.js",{"sha256":"8e51d8cccaa8de8443a51633fd4511e5469e9d00232f148667743b92e10c3f4c","kind":"named","probes":1,"profile":"errorRender","values":[["","ErrorMessage","ErrorMessage"]]}],
  ["test/built-ins/Error/prototype/toString/15.11.4.4-8-2.js",{"sha256":"04434d352267a3ce9766e15bb56c2e39b466755081ccd0708d35085ab9941fc7","kind":"branch","probes":1,"profile":"errorRender","values":[["",null,""]]}],
  ["test/built-ins/Error/prototype/toString/15.11.4.4-9-1.js",{"sha256":"cd89d434a11c596ee8ee23e909c963907a9dca675ccc382123a89479cc34b715","kind":"named","probes":1,"profile":"errorRender","values":[["ErrorName",null,"ErrorName"]]}],
  ["test/built-ins/Error/prototype/toString/S15.11.4.4_A2.js",{"sha256":"9ff5d120634d8b12c4559ef023014ecfe5c19b331c38d5a25080d909954f2b87","kind":"direct","probes":1,"profile":"errorRender","values":[[null,"Error","Error: Error"]]}],
  ["test/built-ins/Error/prototype/toString/undefined-props.js",{"sha256":"13aa32d9ce2e57a4fafbc7fe55b56348227e55fe683f60012bb629d6136f02ed","kind":"literal","probes":4,"profile":"errorRender","values":[[null,null,"Error"],[null,"42","Error: 42"],["24",null,"24"],["24","42","24: 42"]]}],
  ["test/built-ins/Error/tostring-1.js",{"sha256":"f273fd311e262da9ccacabf29ffd76ab0cdd212797a0ad5891e287f87a10c78a","kind":"replacedNew","probes":2,"profile":"errorRender","values":[[null,null,"Error"],[null,null,"[object Error]"]]}],
  ["test/built-ins/Error/tostring-2.js",{"sha256":"63a287147f403a3262a5078159b68d487f7a60391abbe422b780ea694a012408","kind":"replacedCall","probes":2,"profile":"errorRender","values":[[null,null,"Error"],[null,null,"[object Error]"]]}],
]);

const profiles = new Map([
  ["errorRender",{flags:[],modes:["sloppy","strict"]}],
]);
export const { verifyEval, requireSource, trace } = pinned(cases,profiles);
const switched = spec => spec.kind === "replacedNew" || spec.kind === "replacedCall";

function own(target,key,value,enumerable,path) {
  const d = Object.getOwnPropertyDescriptor(target,key);
  if (value === null) return assert.equal(d,undefined,path);
  assert.ok(d && Object.hasOwn(d,"value"),path);
  assert.equal(d.value,value,path);
  assert.equal(d.writable,true,path);
  assert.equal(d.enumerable,enumerable,path);
  assert.equal(d.configurable,true,path);
}

function descriptor(ctx,self,spec,expected,path) {
  const [name,message] = expected;
  const literal = spec.kind === "literal";
  const proto = literal ? ctx.Object.prototype : ctx.Error.prototype;
  assert.equal(Object.getPrototypeOf(self),proto,path);
  own(self,"name",name,true,path);
  own(self,"message",message,literal,path);
}

function tag(ctx,path) {
  const d = Object.getOwnPropertyDescriptor(ctx.Error.prototype,ctx.Symbol.toStringTag);
  assert.deepEqual(d,{value:null,writable:false,enumerable:false,configurable:false},path);
}

function observeCalls(row,mode,spec,source) {
  const {path} = row;
  trace(row,mode,spec,source,ctx => {
    const receivers = new Set();
    let calls = 0;
    function hook(owner,isTag) {
      owner.toString = new Proxy(owner.toString,{
        apply(fn,self,args) {
          const i = calls++;
          assert.ok(i < spec.values.length,path);
          assert.equal(args.length,0,path);
          assert.equal(isTag,spec.kind === "prototype" || (switched(spec) && i === 1),path);
          assert.ok(!receivers.has(self),path);
          receivers.add(self);
          if (spec.kind === "prototype") {
            assert.equal(self,ctx.Error.prototype,path);
            tag(ctx,path);
          } else descriptor(ctx,self,spec,spec.values[i],path);
          const value = Reflect.apply(fn,self,args);
          assert.equal(value,spec.values[i][2],path);
          return value;
        }
      });
    }
    if (spec.kind === "prototype" || switched(spec)) hook(ctx.Object.prototype,true);
    if (spec.kind !== "prototype") hook(ctx.Error.prototype,false);
    return output => {
      assert.equal(output,undefined,path);
      assert.equal(calls,spec.values.length,path);
    };
  });
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const path = row.path;
  const finish = noFailure(ctx,path);
  const method = ctx.Error.prototype.toString;
  const fallback = ctx.Object.prototype.toString;
  own(ctx.Error.prototype,"toString",method,false,path);
  own(ctx.Error.prototype,"name","Error",false,path);
  own(ctx.Error.prototype,"message","",false,path);
  if (switched(spec) || spec.kind === "prototype") {
    assert.equal(ctx.Symbol.toStringTag in ctx.Error.prototype,false,path);
  }
  let seen = 0;
  for (const key of ["sameValue","notSameValue"]) {
    ctx.assert[key] = new Proxy(ctx.assert[key],{
      apply(fn,self,args) {
        assert.ok(seen < spec.values.length,path);
        const value = spec.values[seen++][2];
        assert.equal(key,spec.kind === "direct" ? "notSameValue" : "sameValue",path);
        assert.equal(args.length,["literal","prototype"].includes(spec.kind) ? 2 : 3,path);
        assert.equal(args[0],value,path);
        assert.equal(args[1],spec.kind === "direct" ? undefined : value,path);
        if (args.length === 3) assert.equal(typeof args[2],"string",path);
        return Reflect.apply(fn,self,args);
      }
    });
  }
  return output => {
    assert.equal(output,undefined,path);
    finish();
    assert.equal(seen,spec.kind === "branch" ? 0 : spec.values.length,path);
    own(ctx.Error.prototype,"toString",switched(spec) ? fallback : method,false,path);
    if (spec.kind === "named" || spec.kind === "branch") {
      descriptor(ctx,ctx.errObj,spec,spec.values[0],path);
    }
    if (spec.kind === "prototype") tag(ctx,path);
    observeCalls(row,mode,spec,source);
  };
}

export const errorRender = makeObserver(cases,monitor);
