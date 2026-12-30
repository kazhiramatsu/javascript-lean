// The observations below are independent from the expected strings
// read by the Lean certificate. A fixed engine must trigger review.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";
import { firstDayMetadata } from "./intl-firstday.mjs";

const plans = new Map([
  ["test/intl402/Locale/constructor-options-firstDayOfWeek-valid.js",{
    sha256:"369ad40992563dbe9a68d2a24b61194b7b679b5bd62ba26753a592b2f4404d0a",
    method:"toString",tag:"en",input:"yes",actual:"en-u-fw",expected:"en-u-fw-yes",at:124,
    label:'new Intl.Locale("en", { firstDayOfWeek: yes }).toString() returns "en-u-fw-yes"',
    probe:'new Intl.Locale("en", {firstDayOfWeek:"yes"}).toString()',
  }],
  ["test/intl402/Locale/prototype/firstDayOfWeek/valid-id.js",{
    sha256:"98149035850bf5d1600ae6a0fb89696763a46d1288036d3744c61b03d0af1229",
    method:"firstDayOfWeek",tag:"en-u-fw",actual:"true",expected:"",at:15,
    label:'new Intl.Locale("en-u-fw").firstDayOfWeek returns ""',
    probe:'new Intl.Locale("en-u-fw").firstDayOfWeek',
  }],
  ["test/intl402/Locale/prototype/firstDayOfWeek/valid-options.js",{
    sha256:"c7ab1eb9b44160e0f0d98e445b92ff4d33722e55f06bd5f60f4e16935c2de108",
    method:"firstDayOfWeek",tag:"en",input:NaN,actual:"NaN",expected:"nan",at:109,
    label:'new Intl.Locale("en", { firstDayOfWeek: NaN }).firstDayOfWeek returns "nan"',
    probe:'new Intl.Locale("en", {firstDayOfWeek:NaN}).firstDayOfWeek',
  }],
]);

export function firstDayDifference(path) {
  return plans.has(path);
}

export function firstDayDifferenceMetadata(row,profile="intlFirstDay") {
  firstDayMetadata(row,profile);
  const p=plans.get(row.path);
  assert.ok(p,row.path);
  assert.equal(row.sha256,p.sha256,row.path);
}

export function firstDayMessage(path) {
  const p=plans.get(path);
  assert.ok(p,path);
  return p.label+' Expected SameValue(«"'+p.actual+'"», «"'+p.expected+'"») to be true';
}

function monitor(ctx,p,path) {
  const original = ctx.Intl.Locale;
  const proto = original.prototype;
  const desc = Object.getOwnPropertyDescriptor(proto,p.method);
  const member = p.method === "toString" ? "value" : "get";
  const seen = [];
  let made, read;
  const wrapped = new Proxy(original,{
    construct(fn,args,target) {
      assert.equal(target,wrapped,path);
      assert.equal(made,undefined,path);
      assert.equal(read,undefined,path);
      assert.ok(seen.length < p.at,path);
      const instance = Reflect.construct(fn,args,fn);
      made = {instance,args:Array.from(args)};
      return instance;
    }
  });
  ctx.Intl.Locale = wrapped;
  Object.defineProperty(proto,p.method,{...desc,[member]:new Proxy(desc[member],{
    apply(fn,self,args) {
      assert.ok(made && self===made.instance,path);
      assert.equal(read,undefined,path);
      assert.equal(args.length,0,path);
      read = {value:Reflect.apply(fn,self,args)};
      return read.value;
    }
  })});
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      assert.equal(args.length,3,path);
      assert.ok(made && read,path);
      assert.equal(args[0],read.value,path);
      seen.push({call:made.args,actual:args[0],expected:args[1],label:args[2]});
      made=undefined;
      read=undefined;
      return Reflect.apply(fn,self,args);
    }
  });
  return () => {
    assert.equal(made,undefined,path);
    assert.equal(read,undefined,path);
    assert.equal(seen.length,p.at,path);
    for (const row of seen.slice(0,-1)) assert.equal(row.actual,row.expected,path);
    const {call,actual,expected,label}=seen.at(-1);
    assert.deepEqual([actual,expected,label],[p.actual,p.expected,p.label],path);
    assert.notEqual(actual,expected,path);
    assert.equal(call[0],p.tag,path);
    if (Object.hasOwn(p,"input")) {
      assert.equal(call.length,2,path);
      assert.equal(Object.getPrototypeOf(call[1]),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(call[1]),["firstDayOfWeek"],path);
      assert.equal(Object.getOwnPropertyDescriptor(call[1],"firstDayOfWeek").value,p.input,path);
    } else {
      assert.equal(call.length,1,path);
    }
    return actual;
  };
}

export function observeFirstDayDifference(row,source,harness,mode) {
  firstDayDifferenceMetadata(row);
  const {path}=row;
  const p=plans.get(path);
  assert.equal(sha256(source),p.sha256,path);
  assert.ok(row.modes.includes(mode),path);
  const directive=mode === "strict" ? '"use strict";\n' : "";
  const script=new Script(directive+source,{filename:path});
  const fresh=()=>scriptContext({codeGeneration:{strings:false,wasm:false}});
  function original(instrument) {
    const ctx=fresh();
    for (const file of row.harness)
      new Script(harness.get(file),{filename:"harness/"+file}).runInContext(ctx,{timeout:1000});
    const verify=instrument ? monitor(ctx,p,path) : undefined;
    const errorProto=ctx.Test262Error.prototype;
    assert.throws(()=>script.runInContext(ctx,{timeout:1600}),error=>
      Object.getPrototypeOf(error)===errorProto && error.message===firstDayMessage(path),path);
    return verify?.();
  }
  original(false);
  const traced=original(true);
  const observed=new Script(directive+p.probe,{filename:"intl-firstday-observation.js"})
    .runInContext(fresh(),{timeout:1000});
  assert.equal(observed,p.actual,path);
  assert.equal(observed,traced,path);
  return 1;
}
