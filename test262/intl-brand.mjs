// Run after the unchanged Script in a separate realm. A TypeError thrown
// while obtaining .get or .call is not evidence that an intrinsic ran.
import assert from "node:assert/strict";
import { Script } from "node:vm";

function record(fn, receiver, args, events) {
  const event = {receiver,args};
  events.push(event);
  try { return Reflect.apply(fn,receiver,args); }
  catch (error) { event.error = error; throw error; }
}

function typeErrors(events, type, path) {
  for (const {error} of events) {
    assert.ok(error instanceof type,path);
    assert.equal(error.constructor,type,path);
  }
  assert.equal(new Set(events.map(e => e.error)).size,events.length,path);
}

function scriptRealm(ctx) {
  return new Script("({assert,Intl,Object,TypeError})").runInContext(ctx,{timeout:1000});
}

export function traceIntlBrand(ctx, script, path) {
  const match = /^test\/intl402\/([A-Za-z]+)\/prototype\/([A-Za-z]+)\/branding\.js$/.exec(path);
  assert.ok(match,path);
  const [,family,name] = match;
  const {Intl, Object: obj, TypeError: type} = scriptRealm(ctx);
  const ctor = Intl[family], owner = ctor.prototype;
  const original = Object.getOwnPropertyDescriptor(owner,name);
  assert.ok(original?.configurable,path);
  const field = Object.hasOwn(original,"value") ? "value" : "get";
  const events = [];
  const proxy = new Proxy(original[field],{
    apply(fn,self,args) { return record(fn,self,args,events); }
  });
  Object.defineProperty(owner,name,{...original,[field]:proxy});
  try {
    script.runInContext(ctx,{timeout:1000});
    const loop = family === "Locale" && (field === "get" || ["maximize","minimize","toString"].includes(name));
    assert.equal(events.length,loop ? 8 : 9,path);
    typeErrors(events,type,path);
    const receivers = events.map(e => e.receiver);
    const [,,,,symbol,,plain] = receivers;
    assert.equal(typeof symbol,"symbol",path);
    assert.equal(Symbol.keyFor(symbol),undefined,path);
    assert.equal(symbol.description,undefined,path);
    assert.equal(Object.getPrototypeOf(plain),obj.prototype,path);
    assert.deepEqual(Reflect.ownKeys(plain),[],path);
    const expected = [undefined,null,true,"",symbol,1,plain,...(loop ? [] : [ctor]),owner];
    for (let i = 0; i < events.length; ++i) assert.equal(receivers[i],expected[i],path);
    const objects = new Set([plain]);
    for (const {args} of events) {
      assert.equal(args.length,family === "DurationFormat" ? 1 : 0,path);
      if (args.length) {
        assert.equal(Object.getPrototypeOf(args[0]),obj.prototype,path);
        assert.deepEqual(Reflect.ownKeys(args[0]),["years"],path);
        assert.deepEqual(Object.getOwnPropertyDescriptor(args[0],"years"),
          {value:2,writable:true,enumerable:true,configurable:true},path);
        assert.ok(!objects.has(args[0]),path);
        objects.add(args[0]);
      }
    }
  } finally {
    Object.defineProperty(owner,name,original);
    assert.deepEqual(Object.getOwnPropertyDescriptor(owner,name),original,path);
  }
}

// The pinned variants/branding.js still completes normally. Record the
// exception before delegating its validation to the real assert.throws.
export function traceMissingGetter(ctx, script, path) {
  const {assert: helper, Intl, TypeError: type} = scriptRealm(ctx);
  assert.equal(Object.getOwnPropertyDescriptor(Intl.Locale.prototype,"variants"),undefined,path);
  const original = Object.getOwnPropertyDescriptor(helper,"throws");
  const events = [];
  const value = new Proxy(original.value,{
    apply(fn,self,args) {
      assert.equal(self,helper,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],type,path);
      const thunk = new Proxy(args[1],{
        apply(callback,receiver,list) { return record(callback,receiver,list,events); }
      });
      const n = events.length;
      const result = Reflect.apply(fn,self,[type,thunk]);
      assert.equal(events.length,n + 1,path);
      return result;
    }
  });
  Object.defineProperty(helper,"throws",{...original,value});
  try {
    script.runInContext(ctx,{timeout:1000});
    assert.equal(events.length,8,path);
    typeErrors(events,type,path);
    for (const {error} of events)
      assert.equal(error.message,"Cannot read properties of undefined (reading 'get')",path);
  } finally {
    Object.defineProperty(helper,"throws",original);
    assert.deepEqual(Object.getOwnPropertyDescriptor(helper,"throws"),original,path);
  }
}
