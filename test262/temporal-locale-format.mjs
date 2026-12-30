import assert from "node:assert/strict";
import { Script } from "node:vm";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const route = /^test\/(built-ins|intl402)\/Temporal\/(Duration|Instant|PlainDate|PlainDateTime|PlainMonthDay|PlainTime|PlainYearMonth|ZonedDateTime)\/prototype\/toLocaleString\/(return-string|locales-undefined|options-undefined|dateStyle-timeStyle-undefined|dateStyle-undefined|timeStyle-undefined)\.js$/;
const twoStyles = ["PlainDateTime","Instant","ZonedDateTime"];
const single = new Map([["PlainTime","timeStyle-undefined"],["PlainYearMonth","dateStyle-undefined"]]);

export function localeFormatSite(path) {
  const hit = route.exec(path);
  if (!hit) return;
  const [,folder,family,key] = hit, typed = key === "return-string";
  if (typed !== (folder === "built-ins") || (!typed && family === "Duration")) return;
  const style = key.includes("Style");
  if (style && key !== (single.get(family) || "dateStyle-timeStyle-undefined")) return;
  const epoch = family === "Instant" || family === "ZonedDateTime";
  const count = typed ? (twoStyles.includes(family) ? 2 : 1) :
    style && (single.has(family) || family === "PlainMonthDay") ? 1 : 2;
  return {family,key,typed,style,count,profile:"temporalLocaleFormat",
    features:!typed && epoch ? ["BigInt","Temporal"] : ["Temporal"]};
}

// Capture the actual reference formatter result in the Script realm.
// No concrete locale spelling is used as an oracle.
export function observeLocaleFormat({path},script,ctx) {
  const {family,key,typed,style,count} = localeFormatSite(path);
  const [formatter,descriptor] = new Script(
    '[Intl.DateTimeFormat.prototype,Object.getOwnPropertyDescriptor(Intl.DateTimeFormat.prototype,"format")]'
  ).runInContext(ctx,{timeout:1000});
  const proto = ctx.Temporal[family].prototype;
  let receiver, expected, pending, seen = 0, refs = 0;
  Object.defineProperty(formatter,"format",{...descriptor,get() {
    const format = Reflect.apply(descriptor.get,this,[]);
    return new Proxy(format,{apply(fn,self,args) {
      assert.equal(refs++,0,path);
      assert.equal(args.length,1,path);
      if (family === "ZonedDateTime") {
        assert.equal(Object.getPrototypeOf(args[0]),ctx.Temporal.Instant.prototype,path);
      } else receiver = args[0];
      expected = Reflect.apply(fn,self,args);
      assert.equal(typeof expected,"string",path);
      return expected;
    }});
  }});
  wrap(proto,"toLocaleString",(fn,self,args)=>{
    receiver ??= self;
    assert.equal(self,receiver,path);
    assert.equal(Object.getPrototypeOf(self),proto,path);
    assert.equal(pending,undefined,path);
    if (!typed) {
      assert.equal(refs,1,path);
      const locales = key === "locales-undefined";
      if (style) {
        assert.equal(args.length,2,path);
        const k = seen || family === "PlainTime" ? "timeStyle" : "dateStyle";
        assert.deepEqual(Reflect.ownKeys(args[1]),[k],path);
        assert.equal(args[1][k],undefined,path);
      } else {
        assert.equal(args.length,(locales ? 1 : 2)-seen,path);
        if (!seen) assert.equal(args.at(-1),undefined,path);
      }
      assert.equal(args[0],locales ? undefined : "en",path);
    }
    pending = Reflect.apply(fn,self,args);
    assert.equal(typeof pending,"string",path);
    return pending;
  });
  wrap(ctx.assert,"sameValue",(fn,self,args)=>{
    assert.equal(self,ctx.assert,path);
    assert.equal(typeof pending,"string",path);
    assert.equal(args[0],typed ? "string" : pending,path);
    assert.equal(args[1],typed ? "string" : expected,path);
    const result = Reflect.apply(fn,self,args);
    pending = undefined;
    seen++;
    return result;
  });
  script.runInContext(ctx,{timeout:1000});
  assert.equal(pending,undefined,path);
  assert.equal(seen,count,path);
  assert.equal(refs,typed ? 0 : 1,path);
}
