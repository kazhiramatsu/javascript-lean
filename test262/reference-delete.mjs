import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { pinned, select } from "./function-checked.mjs";
import { expectData } from "./annex-eval-common.mjs";

const cases = new Map([
  ["test/language/types/reference/S8.7.1_A1.js",{"sha256":"981db6a5d9ab3dea8fc0f7683ba321d3e6514bc09fc670fd8dc931999c975004","profile":"referenceDelete","kind":"property","probes":0}],
  ["test/language/types/reference/S8.7.1_A2.js",{"sha256":"212c54bc8df32bcc7c23409b8fed941c31f22eafa6cb2727e9a2dfaf7a283819","profile":"referenceDeleteSloppy","kind":"declared","probes":0}],
  ["test/language/types/reference/S8.7_A5_T1.js",{"sha256":"41a95f5671fcfc377c383e14385c74654ee94b91eae495567d4fcbd189509c47","profile":"referenceDeleteSloppy","kind":"alias","probes":0}],
  ["test/language/types/reference/S8.7_A5_T2.js",{"sha256":"6d2d1fe7cb258becde9b64c4a3433427f64708ab0fac9fd58c6fb02d52f25f68","profile":"referenceDeleteSloppy","kind":"unbound","probes":0}],
]);

const profiles = new Map([
  ["referenceDelete",{flags:[],modes:["sloppy","strict"]}],
  ["referenceDeleteSloppy",{flags:["noStrict"],modes:["sloppy"]}]
]);
export const {verifyEval, requireSource, trace} = pinned(cases,profiles);

function absent(ctx,path,k) {
  assert.equal(Reflect.has(ctx,k),false,path);
}

function install(ctx,path,kind,record) {
  for (const k of ["y","result","obj","__ref"]) absent(ctx,path,k);
  const ctor = ctx.Object;
  const proto = ctor.prototype;
  const finish = noFailure(ctx,path);
  const declared = kind === "alias";
  const aliases = declared || kind === "unbound";
  let count = 0;
  let allocated;
  if (record) {
    assert.ok(aliases,path);
    // Check declaration instantiation on entry to the initializer.
    const proxy = new Proxy(ctor,{
      construct(fn,args,target) {
        assert.equal(count++,0,path);
        assert.equal(target,proxy,path);
        assert.equal(args.length,0,path);
        expectData(path,ctx,"obj",undefined,true,true,false);
        if (declared) expectData(path,ctx,"__ref",undefined,true,true,false);
        else absent(ctx,path,"__ref");
        allocated = Reflect.construct(fn,args,fn);
        return allocated;
      }
    });
    ctx.Object = proxy;
  }
  return result => {
    assert.equal(result,undefined,path);
    finish();
    if (kind === "declared") {
      expectData(path,ctx,"y",1,true,true,false);
      expectData(path,ctx,"result",false,true,true,false);
    } else {
      absent(ctx,path,"y");
      absent(ctx,path,"result");
    }
    if (aliases) {
      const value = ctx.obj;
      if (record) {
        assert.equal(count,1,path);
        assert.equal(value,allocated,path);
      }
      assert.equal(Object.getPrototypeOf(value),proto,path);
      assert.equal(Reflect.ownKeys(value).length,0,path);
      expectData(path,ctx,"obj",value,true,true,false);
      if (declared) expectData(path,ctx,"__ref",value,true,true,false);
      else absent(ctx,path,"__ref");
    } else {
      absent(ctx,path,"obj");
      absent(ctx,path,"__ref");
    }
  };
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const done = install(ctx,row.path,spec.kind,false);
  return result => {
    done(result);
    if (spec.kind === "alias" || spec.kind === "unbound") {
      trace(row,mode,spec,source,t => install(t,row.path,spec.kind,true));
    }
  };
}
export const referenceDelete = makeObserver(select(cases,"referenceDelete"),monitor);
export const referenceDeleteSloppy = makeObserver(select(cases,"referenceDeleteSloppy"),monitor);
