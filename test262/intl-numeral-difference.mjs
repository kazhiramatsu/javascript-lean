import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";
import { numeralMetadata, preflightIntlNumeral } from "./intl-numeral.mjs";

const names=new Map([
  ["test/intl402/DateTimeFormat/prototype/resolvedOptions/resolved-numbering-system-unicode-extensions-and-options.js","DateTimeFormat"],
  ["test/intl402/DurationFormat/prototype/resolvedOptions/resolved-numbering-system-unicode-extensions-and-options.js","DurationFormat"],
  ["test/intl402/NumberFormat/prototype/resolvedOptions/resolved-numbering-system-unicode-extensions-and-options.js","NumberFormat"],
  ["test/intl402/RelativeTimeFormat/prototype/resolvedOptions/resolved-numbering-system-unicode-extensions-and-options.js","RelativeTimeFormat"],
]);
const tag="en-u-nu-arab", option="invalid", actual="en";
const label="Resolved locale for locale="+tag+" with numberingSystem="+option;
const message=label+' Expected SameValue(«"en"», «"en-u-nu-arab"») to be true';

export function numeralDifference(path) {
  return names.has(path);
}

export function numeralMessage(path) {
  assert.ok(numeralDifference(path),path);
  return message;
}

// Only the first locale assertion can justify this classification.
// No success after that point, preflight failure or different exception
// is a witness of this same issue.
export function observeNumeralDifference(row,source,harness,mode) {
  const {path}=row;
  numeralMetadata(row,"intlNumeral");
  assert.ok(numeralDifference(path),path);
  assert.equal(sha256(source),row.sha256,path);
  assert.ok(row.modes.includes(mode),path);
  const name=names.get(path);
  const directive=mode==="strict"?'"use strict";\n':"";
  const script=new Script(directive+source,{filename:path});
  function fresh() {
    const ctx=scriptContext({codeGeneration:{strings:false,wasm:false}});
    for(const file of row.harness)
      new Script(harness.get(file),{filename:"harness/"+file}).runInContext(ctx,{timeout:1000});
    return ctx;
  }
  function failure(ctx) {
    const proto=ctx.Test262Error.prototype;
    assert.throws(()=>script.runInContext(ctx,{timeout:1800}),
      e=>Object.getPrototypeOf(e)===proto && e.message===message,path);
  }
  // First run the unaltered source in a clean realm.
  failure(fresh());

  // The data assumptions are tested independently of the failing call.
  // Keep this run separate so a fresh native constructor is used.
  const control=fresh();
  assert.equal(preflightIntlNumeral(control,path),4,path);
  const minimal=directive+"new Intl."+name+
    '("en-u-nu-arab",{numberingSystem:"invalid"}).resolvedOptions()';
  const observed=new Script(minimal,{filename:"nu-invalid-option.js"})
    .runInContext(control,{timeout:1200});
  assert.equal(Object.getPrototypeOf(observed),control.Object.prototype,path);
  assert.equal(observed.locale,actual,path);
  assert.equal(observed.numberingSystem,"latn",path);

  // A third realm observes one constructor, its one matching receiver,
  // the read of .locale and the complete arguments of the first assertion.
  const ctx=fresh();
  const ctor=Object.getOwnPropertyDescriptor(ctx.Intl,name);
  const proto=ctor.value.prototype;
  const ro=Object.getOwnPropertyDescriptor(proto,"resolvedOptions");
  const equal=Object.getOwnPropertyDescriptor(ctx.assert,"sameValue");
  const events=[];
  let instance;
  const watched=new Proxy(ctor.value,{
    construct(fn,args,target) {
      assert.equal(target,watched,path);
      assert.equal(events.length,0,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],tag,path);
      assert.equal(Object.getPrototypeOf(args[1]),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(args[1]),["numberingSystem"],path);
      assert.equal(Object.getOwnPropertyDescriptor(args[1],"numberingSystem").value,option,path);
      events.push("new");
      instance=Reflect.construct(fn,args,fn);
      assert.equal(Object.getPrototypeOf(instance),proto,path);
      return instance;
    }
  });
  const resolved=new Proxy(ro.value,{
    apply(fn,self,args) {
      assert.ok(self && self===instance,path);
      assert.equal(args.length,0,path);
      assert.equal(events.length,1,path);
      const record=Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(record),ctx.Object.prototype,path);
      assert.equal(Object.getOwnPropertyDescriptor(record,"locale").value,actual,path);
      assert.equal(Object.getOwnPropertyDescriptor(record,"numberingSystem").value,
        observed.numberingSystem,path);
      events.push("resolvedOptions");
      return new Proxy(record,{
        get(target,key,receiver) {
          assert.equal(key,"locale",path);
          events.push(key);
          return Reflect.get(target,key,receiver);
        }
      });
    }
  });
  const comparison=new Proxy(equal.value,{
    apply(fn,self,args) {
      assert.equal(self,ctx.assert,path);
      assert.deepEqual(Array.from(args),[actual,tag,label],path);
      events.push("sameValue");
      return Reflect.apply(fn,self,args);
    }
  });
  try {
    Object.defineProperty(ctx.Intl,name,{...ctor,value:watched});
    Object.defineProperty(proto,"resolvedOptions",{...ro,value:resolved});
    Object.defineProperty(ctx.assert,"sameValue",{...equal,value:comparison});
    failure(ctx);
    assert.deepEqual(events,["new","resolvedOptions","locale","sameValue"],path);
  } finally {
    Object.defineProperty(ctx.assert,"sameValue",equal);
    Object.defineProperty(proto,"resolvedOptions",ro);
    Object.defineProperty(ctx.Intl,name,ctor);
  }
  return 1;
}
