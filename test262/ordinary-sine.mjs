import assert from "node:assert/strict";
import { makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

import { expectData } from "./annex-eval-common.mjs";
import { pinned, select } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/statements/function/S13_A18.js",{"sha256":"cf395ffcb4e58894b43202bfa59d46ea2b889f9de7560db8e94f74455862e908","kind":"privateName","profile":"ordinarySine"}],
]);


const profiles = new Map([["ordinarySine",{flags:[],modes:["sloppy","strict"]}]]);
const {verifyEval,requireSource,trace} = pinned(cases,profiles);
export {verifyEval};

function watch(ctx,path) {
  const object = ctx.Math;
  const descriptor = Object.getOwnPropertyDescriptor(object,"sin");
  const inputs = [0.5 + 0.0001,0.5];
  const outputs = [];
  const value = new Proxy(descriptor.value,{apply(fn,receiver,args) {
    assert.equal(receiver,object,path);
    assert.equal(args.length,1,path);
    assert.ok(outputs.length < inputs.length,path);
    assert.equal(args[0],inputs[outputs.length],path);
    const result = Reflect.apply(fn,receiver,args);
    assert.equal(typeof result,"number",path);
    outputs.push(result);
    return result;
  }});
  Object.defineProperty(object,"sin",{...descriptor,value});
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(outputs.length,2,path);
    assert.equal(ctx.__val,(outputs[0]-outputs[1])/0.0001,path);
  };
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row, object = ctx.Math, sin = object.sin;
  const clean = noFailure(ctx,path), checks = sameChecks(ctx,path,[]);
  const privateNames = () => {
    for (const key of ["sinx","derivative","x","f","dx"]) {
      assert.equal(key in ctx,false,path);
    }
  };
  privateNames();
  return result => {
    clean();
    checks();
    assert.equal(result,undefined,path);
    assert.equal(ctx.Math,object,path);
    assert.equal(object.sin,sin,path);
    privateNames();
    assert.equal(typeof ctx.__val,"number",path);
    expectData(path,ctx,"__val",ctx.__val,true,true,false);
    trace(row,mode,spec,source,other => watch(other,path));
  };
}
export const ordinarySine = makeObserver(select(cases,"ordinarySine"),monitor);
