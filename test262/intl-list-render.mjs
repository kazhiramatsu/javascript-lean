// The fixed metadata sometimes says en-US for a constructor receiving
// es-ES. Check the invocation and the observed patterns independently.
import assert from "node:assert/strict";

const keys = {
  "en-us-default": ["en-US",undefined," and ",", ",", ",", and "],
  "en-us-disjunction": ["en-US",{type:"disjunction"}," or ",", ",", ",", or "],
  "en-us-short": ["en-US",{style:"short"}," & ",", ",", ",", & "],
  "en-us-unit": ["en-US",{type:"unit"},", ",", ",", ",", "],
  "en-us-narrow": ["en-US",{style:"narrow",type:"unit"}," "," "," "," "],
  "es-es-long": ["es-ES",{style:"long",type:"unit"}," y ",", ",", "," y "],
  "es-es-short": ["es-ES",{style:"short",type:"unit"}," y ",", ",", ",", "],
  "es-es-narrow": ["es-ES",{style:"narrow",type:"unit"}," "," "," "," "],
};

export function listRenderSite(path) {
  const matched = /^test\/intl402\/ListFormat\/prototype\/(format|formatToParts)\/([a-z-]+)\.js$/.exec(path);
  if (!matched || !Object.hasOwn(keys,matched[2])) return;
  const [locale,options,pair,start,middle,end] = keys[matched[2]];
  return {method:matched[1],locale,options,pair,start,middle,end};
}

function plan(path) {
  const p = listRenderSite(path);
  assert.ok(p,path);
  return p;
}

export function listRenderMetadata(row,profile) {
  plan(row.path);
  assert.equal(profile,"intlListRender",row.path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.ListFormat"],[],["assert.js","sta.js"],["sloppy","strict"]],row.path);
}

// These are assumptions about locale data, checked at all four positions.
// They are not extrapolated to unrelated Spanish lists.
function compose(p,items) {
  const result = [];
  for (let i=0;i<items.length;++i) {
    if (i) {
      const value = items.length === 2 ? p.pair : i === 1 ? p.start :
        i === items.length-1 ? p.end : p.middle;
      result.push({type:"literal",value});
    }
    result.push({type:"element",value:items[i]});
  }
  return result;
}

function verifySlots(ctx,lf,p,path) {
  const slots = lf.resolvedOptions();
  assert.equal(slots.locale,p.locale,path);
  assert.equal(slots.style,p.options?.style ?? "long",path);
  assert.equal(slots.type,p.options?.type ?? "conjunction",path);
  assert.equal(Object.getPrototypeOf(lf),ctx.Intl.ListFormat.prototype,path);
}

function verifyResult(ctx,path,method,out,expected) {
  if (method === "format") {
    assert.equal(out,expected.map(x => x.value).join(""),path);
    return;
  }
  assert.ok(Array.isArray(out),path);
  assert.equal(Object.getPrototypeOf(out),ctx.Array.prototype,path);
  assert.equal(out.length,expected.length,path);
  const seen = new Set();
  for (let i=0;i<out.length;i++) {
    assert.ok(!seen.has(out[i]),path);
    seen.add(out[i]);
    assert.equal(Object.getPrototypeOf(out[i]),ctx.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(out[i]),["type","value"],path);
    for (const name of ["type","value"]) {
      assert.deepEqual(Object.getOwnPropertyDescriptor(out[i],name),
        {value:expected[i][name],writable:true,enumerable:true,configurable:true},path);
    }
  }
}

export function preflightIntlListRender(ctx,path) {
  const p = plan(path);
  assert.deepEqual(Array.from(ctx.Intl.getCanonicalLocales(p.locale)),[p.locale],path);
  const lf = new ctx.Intl.ListFormat(p.locale,p.options);
  verifySlots(ctx,lf,p,path);
  for (const example of [["oak","rose"],["oak","rose","maple","fern"]]) {
    const result = compose(p,example);
    verifyResult(ctx,path,"format",lf.format(example),result);
    verifyResult(ctx,path,"formatToParts",lf.formatToParts(example),result);
  }
  return p;
}

function replace(owner,key,handler,stack) {
  const old = Object.getOwnPropertyDescriptor(owner,key);
  Object.defineProperty(owner,key,{...old,value:new Proxy(old.value,handler)});
  stack.push(() => Object.defineProperty(owner,key,old));
}

export function traceIntlListRender(ctx,script,path) {
  const p = preflightIntlListRender(ctx,path);
  const undo = [], ctor = ctx.Intl.ListFormat;
  const iterator = ctx.Symbol.iterator;
  const values = ctx.Array.prototype[iterator];
  const builtIn = Object.getPrototypeOf(Reflect.apply(values,new ctx.Array(),[]));
  const emitted = new WeakMap(), active = new WeakSet();
  let lf, user, current, total = 0;
  const words = ["foo","bar","baz","quux"];

  function userHooks() {
    user = ctx.CustomIterator.prototype;
    replace(user,iterator,{
      apply(fn,self,args) {
        assert.equal(current.kind,2,path);
        assert.equal(current.receiver,self,path);
        assert.equal(args.length,0,path);
        assert.equal(++current.opened,1,path);
        assert.equal(self.i,0,path);
        const result = Reflect.apply(fn,self,args);
        assert.equal(result,self,path);
        return result;
      },
    },undo);
    replace(user,"next",{
      apply(fn,self,args) {
        assert.equal(current.kind,2,path);
        assert.equal(current.receiver,self,path);
        assert.equal(current.opened,1,path);
        assert.equal(args.length,0,path);
        assert.equal(self.i,current.steps,path);
        assert.equal(self.array,current.array,path);
        const index = current.steps++;
        const item = Reflect.apply(fn,self,args);
        assert.equal(Object.getPrototypeOf(item),ctx.Object.prototype,path);
        if (index === current.items.length) {
          assert.deepEqual(Reflect.ownKeys(item),["done"],path);
          assert.equal(item.done,true,path);
          assert.equal(self.i,index,path);
        } else {
          assert.ok(index < current.items.length,path);
          assert.deepEqual(Reflect.ownKeys(item),["value","done"],path);
          assert.equal(item.done,false,path);
          assert.equal(item.value,current.items[index],path);
          assert.equal(self.i,index+1,path);
        }
        return item;
      },
    },undo);
  }
  function followArray() {
    replace(ctx.Array.prototype,iterator,{
      apply(fn,self,args) {
        const cursor = Reflect.apply(fn,self,args);
        emitted.set(cursor,{source:self});
        if (current && current.kind === 0 && current.array === self) {
          assert.equal(args.length,0,path);
          assert.equal(++current.opened,1,path);
          current.iterator = cursor;
        }
        return cursor;
      },
    },undo);
    replace(Object.getPrototypeOf(builtIn),iterator,{
      apply(fn,self,args) {
        const cursor = Reflect.apply(fn,self,args);
        if (current && current.kind === 1 && current.receiver === self) {
          assert.equal(args.length,0,path);
          assert.equal(++current.opened,1,path);
          assert.equal(cursor,self,path);
          current.iterator = cursor;
        }
        return cursor;
      },
    },undo);
    replace(builtIn,"next",{
      apply(fn,self,args) {
        const item = Reflect.apply(fn,self,args);
        if (current && self === current.iterator) {
          assert.equal(args.length,0,path);
          assert.equal(current.opened,1,path);
          const index = current.steps++;
          assert.equal(item.done,index === current.items.length,path);
          assert.equal(item.value,current.items[index],path);
        }
        return item;
      },
    },undo);
  }
  try {
    followArray();
    replace(ctx.Intl,"ListFormat",{
      apply() { assert.fail(path); },
      construct(fn,args,target) {
        assert.equal(lf,undefined,path);
        assert.equal(target,ctx.Intl.ListFormat,path);
        assert.equal(args.length,p.options ? 2 : 1,path);
        assert.equal(args[0],p.locale,path);
        if (p.options) {
          assert.equal(Object.getPrototypeOf(args[1]),ctx.Object.prototype,path);
          assert.deepEqual(Reflect.ownKeys(args[1]),Object.keys(p.options),path);
          for (const [k,v] of Object.entries(p.options)) assert.equal(args[1][k],v,path);
        }
        lf = Reflect.construct(fn,args);
        verifySlots(ctx,lf,p,path);
        userHooks();
        return lf;
      },
    },undo);
    replace(ctor.prototype,p.method,{
      apply(fn,self,args) {
        assert.equal(self,lf,path);
        assert.equal(args.length,1,path);
        const [receiver] = args, kind = Math.floor(total/5);
        const items = kind === 3 ? Array.from("foo") : words.slice(0,total%5);
        total++;
        let array;
        if (kind === 3) {
          assert.equal(receiver,"foo",path);
        } else {
          assert.ok(!active.has(receiver),path);
          active.add(receiver);
          if (kind === 0) array = receiver;
          else if (kind === 1) {
            assert.equal(Object.getPrototypeOf(receiver),builtIn,path);
            array = emitted.get(receiver)?.source;
          } else {
            assert.equal(Object.getPrototypeOf(receiver),user,path);
            assert.deepEqual(Reflect.ownKeys(receiver),["i","array"],path);
            assert.equal(receiver.i,0,path);
            array = receiver.array;
          }
          assert.ok(Array.isArray(array),path);
          assert.equal(Object.getPrototypeOf(array),ctx.Array.prototype,path);
          assert.equal(array.length,items.length,path);
          for (let i=0;i<items.length;i++) assert.equal(array[i],items[i],path);
        }
        current = {receiver,array,kind,items,steps:0,opened:0};
        const out = Reflect.apply(fn,self,args);
        if (kind !== 3) {
          assert.equal(current.opened,1,path);
          assert.equal(current.steps,items.length+1,path);
        }
        current = undefined;
        verifyResult(ctx,path,p.method,out,compose(p,items));
        return out;
      },
    },undo);
    assert.equal(script.runInContext(ctx,{timeout:1800}),undefined,path);
    assert.equal(total,16,path);
    return p;
  } finally {
    for (const restore of undo.reverse()) restore();
  }
}
