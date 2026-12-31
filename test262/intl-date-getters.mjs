import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";
import {dateOptionKeys} from "./intl-date-offset.mjs";

const files=new Map([
  ["test/intl402/DateTimeFormat/constructor-calendar-numberingSystem-order.js","e7a6307975db3bf0b41aa1fb7a772dc1c8ec5d52bcc749670911285d06738405"]
]);
export const intlDateGettersSite=path=>files.has(path);
export function intlDateGettersMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,"intlDateGetters",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],["compareArray.js"],["assert.js","sta.js","compareArray.js"],
      ["sloppy","strict"]],path);
}

export function observeIntlDateGetters(row,script,ctx) {
  intlDateGettersMetadata(row,"intlDateGetters");
  const {path}=row;
  const undo=[],fields=dateOptionKeys.slice(0,4),keys=[],events=[];
  let inside=false,access,log,calls=0,checked=0;
  try {
    hookNumberUnit(undo,ctx.Array.prototype,"push",{apply(fn,self,args) {
      if(!inside) return Reflect.apply(fn,self,args);
      assert.equal(access,fields[events.length],path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],access,path);
      log??=self;
      assert.equal(log,self,path);
      assert.equal(Object.getPrototypeOf(self),ctx.Array.prototype,path);
      assert.equal(self.length,events.length,path);
      events.push(access);
      const length=Reflect.apply(fn,self,args);
      assert.equal(length,events.length,path);
      return length;
    }},path);
    hookNumberUnit(undo,ctx.Intl,"DateTimeFormat",{construct(fn,args,target) {
      assert.equal(++calls,1,path);
      assert.equal(target,ctx.Intl.DateTimeFormat,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],undefined,path);
      const bag=args[1];
      assert.equal(Object.getPrototypeOf(bag),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(bag),fields,path);
      for(const k of fields) {
        const d=Object.getOwnPropertyDescriptor(bag,k);
        assert.deepEqual([typeof d.get,d.set,d.enumerable,d.configurable],
          ["function",undefined,true,true],path);
      }
      const proxy=new Proxy(Object.create(null),{get(_,k) {
        assert.equal(k,dateOptionKeys[keys.length],path);
        keys.push(k);
        access=k;
        const out=Reflect.get(bag,k,bag);
        access=undefined;
        assert.equal(out,undefined,path);
        assert.equal(events.length,Math.min(4,keys.length),path);
        return out;
      }});
      inside=true;
      let out;
      try { out=Reflect.construct(fn,[undefined,proxy],target); }
      finally { inside=false; }
      assert.deepEqual(keys,dateOptionKeys,path);
      assert.deepEqual(events,fields,path);
      return out;
    }},path);
    hookNumberUnit(undo,ctx.assert,"compareArray",{apply(fn,self,args) {
      assert.equal(++checked,1,path);
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],log,path);
      assert.notEqual(args[1],log,path);
      for(const a of args) {
        assert.equal(Object.getPrototypeOf(a),ctx.Array.prototype,path);
        assert.deepEqual(Array.from(a),fields,path);
      }
      return Reflect.apply(fn,self,args);
    }},path);
    assert.equal(script.runInContext(ctx,{timeout:4000}),undefined,path);
    assert.deepEqual([calls,checked],[1,1],path);
    return checked;
  } finally { for(const restore of undo) restore(); }
}
