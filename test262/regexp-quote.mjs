// Check the two evaluations independently. The trace leaves eval itself
// unwrapped and compares behaviour without requiring one exact spelling.
import assert from "node:assert/strict";
import { pinned } from "./function-checked.mjs";

const prefix = "test/built-ins/RegExp/prototype/source/";
const profiles = new Map([
  ["regExpQuoteUnicode",{flags:[],modes:["sloppy","strict"]}],
  ["regExpQuote",{flags:[],modes:["sloppy","strict"]}],
]);
const cases = new Map([
  ["value-empty.js","be08753476e6744bbb4466afdabd551d752a0c44394c94d60999ab8ebe8e6248",[1]],
  ["value-line-terminator.js","20b2d7f8d16f6b9c6b4f2cabf33e9697ee50abb7de02a762d6d4b4227f93a1f3",[5]],
  ["value-slash.js","72dcd9a8381f22942f9a297d04cf1a2986d8e64e6d6609c1dfe18378776283f7",[3]],
  ["value-u.js","609fd7f0aecaed08412649ff96e566763df26199ff8b617b5731d8293c0233ac",[2,2],"regExpQuoteUnicode","u"],
  ["value.js","2bd0e7814243dd8fab3dfc608bbb0a4bfabcef1a16a822e526db64420046a41e",[12]],
].map(([file,sha256,counts,profile = "regExpQuote",flags = ""]) =>
  [prefix+file,{sha256,counts,profile,flags,dynamic:true}]));
const {verifyEval, requireSource, trace} = pinned(cases,profiles);

export const quotationProfile = p => profiles.has(p);

function monitor(ctx,spec,path) {
  const proto = ctx.RegExp.prototype;
  const source = Object.getOwnPropertyDescriptor(proto,"source");
  const test = Object.getOwnPropertyDescriptor(proto,"test");
  const flags = Object.getOwnPropertyDescriptor(proto,"flags").get;
  const events = [];
  const originalEval = ctx.eval;
  Object.defineProperty(proto,"source",{...source,get:new Proxy(source.get,{
    apply(fn,self,args) {
      assert.equal(args.length,0,path);
      const value = Reflect.apply(fn,self,args);
      assert.equal(typeof value,"string",path);
      assert.equal(Reflect.apply(flags,self,[]),spec.flags,path);
      events.push({original:self,count:0});
      return value;
    }
  })});
  Object.defineProperty(proto,"test",{...test,value:new Proxy(test.value,{
    apply(fn,self,args) {
      const event = events.at(-1);
      assert.ok(event,path);
      assert.equal(args.length,1,path);
      assert.equal(typeof args[0],"string",path);
      assert.notEqual(self,event.original,path);
      assert.equal(self,ctx.re,path);
      assert.equal(Object.getPrototypeOf(self),proto,path);
      assert.equal(Reflect.apply(flags,self,[]),spec.flags,path);
      event.copy ??= self;
      assert.equal(self,event.copy,path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,Reflect.apply(fn,event.original,args),path);
      assert.equal(self.lastIndex,0,path);
      assert.equal(event.original.lastIndex,0,path);
      ++event.count;
      return result;
    }
  })});
  return () => {
    assert.equal(ctx.eval,originalEval,path);
    assert.deepEqual(events.map(e => e.count),spec.counts,path);
    const objects = events.flatMap(e => [e.original,e.copy]);
    assert.equal(new Set(objects).size,objects.length,path);
    assert.equal(ctx.re,events.at(-1).copy,path);
  };
}

export function quotationPlan(row,profile,source,harness) {
  assert.equal(verifyEval(row,profile,harness),true,row.path);
  const spec = cases.get(row.path);
  requireSource(row,spec,source);
  return (ctx,mode) => {
    assert.ok(!Object.hasOwn(ctx,"re"),row.path);
    const originalEval = ctx.eval, proto = ctx.RegExp.prototype;
    return () => {
      assert.equal(ctx.eval,originalEval,row.path);
      assert.equal(Object.getPrototypeOf(ctx.re),proto,row.path);
      assert.equal(ctx.re.flags,spec.flags,row.path);
      assert.equal(ctx.re.lastIndex,0,row.path);
      trace(row,mode,spec,source,other => monitor(other,spec,row.path));
    };
  };
}
