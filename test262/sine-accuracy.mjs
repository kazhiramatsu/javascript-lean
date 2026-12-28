import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { expectData } from "./annex-eval-common.mjs";
import { pinned, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/statements/function/S13.2.1_A5_T2.js",{"sha256":"b656c453c88eb0e25aa5204f2f3405258e8d4849c5960d6fe187ddbd90f8c6e7","kind":"threshold","profile":"sineAccuracyDiagnostic"}],
]);
const profile = "sineAccuracyDiagnostic";
const profiles = new Map([[profile,{flags:[],modes:["sloppy","strict"]}]]);
const {verifyEval,requireSource} = pinned(cases,profiles);

function observe(row,mode,source,harness,traced) {
  const {path} = row;
  const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
  for (const key of scripts.keys()) {
    new Script(harness.get(key),{filename:"harness/"+key}).runInContext(ctx,{timeout:1000});
  }
  const errorProto = ctx.Test262Error.prototype;
  const math = ctx.Math;
  const dx = 0.0001;
  assert.equal(math.PI,Math.PI,path);
  const input = [dx,0,2*math.PI+dx,2*math.PI], values = [];
  if (traced) {
    const d = Object.getOwnPropertyDescriptor(math,"sin");
    const value = new Proxy(d.value,{apply(fn,receiver,args) {
      assert.equal(receiver,undefined,path);
      assert.equal(args.length,1,path);
      assert.ok(values.length < input.length,path);
      assert.equal(args[0],input[values.length],path);
      const result = Reflect.apply(fn,receiver,args);
      assert.equal(typeof result,"number",path);
      values.push(result);
      return result;
    }});
    Object.defineProperty(math,"sin",{...d,value});
  }
  const text = (mode === "strict" ? '"use strict";\n' : "") + source;
  const script = new Script(text,{filename:path});
  let thrown = false, completed;
  try { completed = script.runInContext(ctx,{timeout:1000}); }
  catch (e) {
    assert.equal(Object.getPrototypeOf(e),errorProto,path);
    thrown = true;
  }
  assert.equal(completed,undefined,path);
  assert.equal(typeof ctx.derivative,"function",path);
  expectData(path,ctx,"derivative",ctx.derivative,true,true,false);
  if (!traced) return {thrown};
  assert.equal(values.length,4,path);
  const gap = Math.abs((values[0]-values[1])/dx - (values[2]-values[3])/dx);
  assert.equal(thrown,gap >= 1/65536,path);
  return {thrown,gap:String(gap),threshold:1/65536,calls:values.length};
}

// Deliberately separate from a normal Script pass or matched total.
export function diagnoseSine(row,source,harness) {
  assert.equal(verifyEval(row,profile,harness),false,row.path);
  requireSource(row,cases.get(row.path),source);
  return row.modes.map(mode => {
    const primary = observe(row,mode,source,harness,false);
    const trace = observe(row,mode,source,harness,true);
    assert.equal(trace.thrown,primary.thrown,row.path);
    return {mode,...trace};
  });
}
