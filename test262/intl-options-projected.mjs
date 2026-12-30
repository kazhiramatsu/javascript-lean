import assert from "node:assert/strict";

const files = new Map([
  ["test/intl402/NumberFormat/constructor-compactDisplay-compact.js","9bc70aede4217914ec20dfc15056bb37d5454c63fa380ed8f98f03ae3a0a9319"],
  ["test/intl402/NumberFormat/constructor-compactDisplay-no-compact.js","61dd9179766352b52df0be33343331ee23da59d21b66d2b186ec301558b00497"],
  ["test/intl402/NumberFormat/constructor-notation.js","0b2c6d7cff48dfd3713fdc55c9389c510b636a0b88de13b95e878a65ed00e59d"],
  ["test/intl402/NumberFormat/constructor-signDisplay.js","d0a25600a871f36e3b2957f0b16258f9b0050a76dcec7e75a656bdad9a34c3d3"],
  ["test/intl402/NumberFormat/constructor-unitDisplay.js","d23f802c7f8fa2081afdec773c0ad4b88396fce40e1335d9e6a87c3503da3079"],
  ["test/intl402/NumberFormat/currencyDisplay-unit.js","d3ddbe1e41ddeaa2d31aea674001c7b9c2b1624c9564c09ace1b3aa8531b2e8d"],
  ["test/intl402/NumberFormat/prototype/resolvedOptions/compactDisplay.js","ad75c6f48a35c8b80d022e14867fdb346a593830b49b6fb487fabf7c3ea7bf32"],
  ["test/intl402/NumberFormat/prototype/resolvedOptions/roundingMode.js","778742f4caddfdccd552291418008e8daa56a73fb3b7debcb305e38072fcf2b0"],
  ["test/intl402/NumberFormat/style-unit.js","04dd9bbab315cb7719fac865a6bcfcf084799dcf9edc2c28e2518ec9d4337c09"],
  ["test/intl402/NumberFormat/constructor-signDisplay-negative.js","212b894f68752031b90490943d1bf5ff7185d8798ffd048822a4f7bcaf01c8dd"]
]);
const helper = path => path.endsWith("/constructor-signDisplay-negative.js");
export const intlOptionsProjectedSite = path => files.has(path);

export function intlOptionsProjectedMetadata(row,profile) {
  const {path} = row;
  assert.ok(files.has(path),path);
  assert.equal(profile,helper(path) ? "intlOptionsProjectedProperty" : "intlOptionsProjected",path);
  assert.equal(row.sha256,files.get(path),path);
  const includes = helper(path) ? ["propertyHelper.js"] : [];
  const v3 = helper(path) || path.endsWith("/roundingMode.js");
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[v3 ? "Intl.NumberFormat-v3" : "Intl.NumberFormat-unified"],
      includes,["assert.js","sta.js",...includes],["sloppy","strict"]],path);
}

const forms = [undefined,"standard","scientific","engineering"];
const method = Symbol("toString");

function plan(path) {
  const output = [];
  function push(key,options,value,extra={}) {
    output.push({key,options,value,has:true,...extra});
  }
  switch (path.split("/").at(-1)) {
    case "constructor-compactDisplay-compact.js":
      for (const compactDisplay of [undefined,"short","long"])
        push("compactDisplay",{notation:"compact",compactDisplay},compactDisplay ?? "short");
      break;
    case "constructor-compactDisplay-no-compact.js":
      for (const notation of forms) for (const compactDisplay of [undefined,"short","long"])
        push("compactDisplay",{notation,compactDisplay},undefined);
      break;
    case "constructor-notation.js":
      for (const notation of [...forms,"compact"])
        push("notation",{notation},notation ?? "standard");
      break;
    case "constructor-signDisplay.js":
      for (const signDisplay of [undefined,"auto","never","always","exceptZero"])
        push("signDisplay",{signDisplay},signDisplay ?? "auto");
      break;
    case "constructor-signDisplay-negative.js":
      push("signDisplay",{signDisplay:"negative"},"negative",{has:false});
      break;
    case "constructor-unitDisplay.js":
      for (const unit of ["hour","percent",undefined]) {
        for (const unitDisplay of [undefined,"short","narrow","long"]) {
          if (unit) push("unitDisplay",{style:"unit",unitDisplay,unit},unitDisplay ?? "short");
          else push("unitDisplay",{style:"percent",unitDisplay},undefined);
        }
      }
      for (const unitDisplay of ["","Short","s","\u017fhort"])
        push("unitDisplay",{unitDisplay},undefined,{reject:true});
      break;
    case "currencyDisplay-unit.js":
      for (const style of ["currency","percent"]) {
        for (const currencyDisplay of [undefined,"narrowSymbol",method]) {
          const money = style === "currency";
          const opts = money ? {style,currency:"EUR",currencyDisplay} : {style,currencyDisplay};
          const value = money ? currencyDisplay === undefined ? "symbol" : "narrowSymbol" : undefined;
          push("currencyDisplay",opts,value,{has:false,converted:"narrowSymbol"});
        }
      }
      break;
    case "style-unit.js":
      for (const style of [undefined,"unit",method])
        push("style",{style,unit:"gigabit"},style === undefined ? "decimal" : "unit",
          {has:false,converted:"unit"});
      break;
    case "compactDisplay.js":
      for (const notation of forms)
        push("compactDisplay",{notation,compactDisplay:"long"},undefined,{
          membership:"There should be no compactDisplay property with notation="+notation,
          label:"The compactDisplay property should be undefined with notation="+notation
        });
      push("compactDisplay",{notation:"compact",compactDisplay:"long"},"long",{
        membership:"There should be a compactDisplay property with notation=compact",
        label:"The compactDisplay property should be defined with notation=compact"
      });
      break;
    case "roundingMode.js":
      push("roundingMode",{},"halfExpand",{has:false,label:"default"});
      for (const roundingMode of ["ceil","floor","expand","trunc","halfCeil","halfFloor",
        "halfExpand","halfTrunc","halfEven"]) push("roundingMode",{roundingMode},roundingMode,{has:false});
      break;
    default:
      assert.fail(path);
  }
  return output;
}

const descriptor = value => ({value,writable:true,enumerable:true,configurable:true});

export function traceIntlOptionsProjected(ctx,script,path) {
  assert.ok(files.has(path),path);
  const rows = plan(path), clean = [];
  const receivers = new Set(), records = new Set(), errors = new Set();
  const literals = new Set(), lists = new Set(), prototype = ctx.Intl.NumberFormat.prototype;
  let phase = "idle", cursor = 0, current, record, methodOwner, conversions = 0;
  function patch(owner,key,handler) {
    const d = Object.getOwnPropertyDescriptor(owner,key);
    const proxy = new Proxy(d.value,handler);
    Object.defineProperty(owner,key,{...d,value:proxy});
    clean.push(() => Object.defineProperty(owner,key,d));
    return proxy;
  }
  function end() {
    cursor++;
    phase = "idle";
  }
  function fresh(seen,o,expected) {
    assert.equal(Object.getPrototypeOf(o),expected,path);
    assert.ok(!seen.has(o),path);
    seen.add(o);
  }
  function prepare(options,row) {
    let restore;
    assert.deepEqual(Reflect.ownKeys(options),Object.keys(row.options),path);
    for (const [name,value] of Object.entries(row.options)) {
      if (value !== method) {
        assert.equal(options[name],value,path);
        continue;
      }
      assert.equal(name,row.key,path);
      const owner = options[name];
      if (methodOwner) assert.equal(owner,methodOwner,path);
      else methodOwner = owner;
      assert.equal(Object.getPrototypeOf(owner),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(owner),["toString"],path);
      const d = Object.getOwnPropertyDescriptor(owner,"toString");
      let calls = 0;
      Object.defineProperty(owner,"toString",{...d,value:new Proxy(d.value,{
        apply(fn,self,args) {
          assert.equal(phase,"construct",path);
          assert.equal(self,owner,path);
          assert.equal(args.length,0,path);
          assert.equal(calls++,0,path);
          const result = Reflect.apply(fn,self,args);
          assert.equal(result,row.converted,path);
          conversions++;
          return result;
        }
      })});
      restore = () => {
        Object.defineProperty(owner,"toString",d);
        assert.equal(calls,1,path);
      };
    }
    return restore;
  }
  try {
    const wrapped = patch(ctx.Intl,"NumberFormat",{
      apply() { assert.fail(path); },
      construct(fn,args,target) {
        const row = rows[cursor];
        assert.equal(phase,row.reject ? "thunk" : "idle",path);
        assert.equal(target,wrapped,path);
        assert.equal(args.length,2,path);
        fresh(lists,args[0],ctx.Array.prototype);
        assert.ok(Array.isArray(args[0]) && args[0].length === 0,path);
        fresh(literals,args[1],ctx.Object.prototype);
        phase = "construct";
        const restore = prepare(args[1],row);
        try {
          current = Reflect.construct(fn,args,target);
        } catch (error) {
          assert.equal(row.reject,true,path);
          fresh(errors,error,ctx.RangeError.prototype);
          phase = "range";
          throw error;
        } finally {
          restore?.();
        }
        assert.ok(!row.reject,path);
        fresh(receivers,current,prototype);
        phase = "resolve";
        return current;
      }
    });
    patch(prototype,"resolvedOptions",{apply(fn,self,args) {
      assert.equal(phase,"resolve",path);
      assert.equal(self,current,path);
      assert.equal(args.length,0,path);
      record = Reflect.apply(fn,self,args);
      fresh(records,record,ctx.Object.prototype);
      const row = rows[cursor], present = row.value !== undefined;
      assert.deepEqual(Object.getOwnPropertyDescriptor(record,row.key),
        present ? descriptor(row.value) : undefined,path);
      if (helper(path)) {
        phase = "probe";
        return record;
      }
      phase = row.has ? "membership" : "read";
      return new Proxy(record,{
        has(o,key) {
          assert.equal(phase,"membership",path);
          assert.equal(key,row.key,path);
          const found = Reflect.has(o,key);
          assert.equal(found,present,path);
          phase = "hasCheck";
          return found;
        },
        get(o,key,receiver) {
          assert.equal(phase,"read",path);
          assert.equal(key,row.key,path);
          const value = Reflect.get(o,key,receiver);
          assert.equal(value,row.value,path);
          phase = "valueCheck";
          return value;
        }
      });
    }});
    if (helper(path)) {
      patch(ctx,"verifyProperty",{apply(fn,self,args) {
        assert.equal(phase,"probe",path);
        const row = rows[cursor];
        assert.equal(args.length,3,path);
        assert.equal(args[0],record,path);
        assert.equal(args[1],row.key,path);
        assert.deepEqual({...args[2]},descriptor(row.value),path);
        const result = Reflect.apply(fn,self,args);
        assert.equal(result,true,path);
        assert.ok(!Object.hasOwn(record,row.key),path);
        end();
        return result;
      }});
    } else {
      patch(ctx.assert,"sameValue",{apply(fn,self,args) {
        assert.equal(self,ctx.assert,path);
        const row = rows[cursor], has = phase === "hasCheck";
        if (!has) assert.equal(phase,"valueCheck",path);
        const label = has ? row.membership : row.label;
        const value = has ? row.value !== undefined : row.value;
        assert.deepEqual(Array.from(args),[value,value,...(label ? [label] : [])],path);
        const result = Reflect.apply(fn,self,args);
        if (has) phase = "read";
        else end();
        return result;
      }});
      patch(ctx.assert,"throws",{apply(fn,self,args) {
        assert.equal(self,ctx.assert,path);
        assert.equal(phase,"idle",path);
        assert.equal(rows[cursor].reject,true,path);
        assert.equal(args.length,2,path);
        assert.equal(args[0],ctx.RangeError,path);
        assert.equal(typeof args[1],"function",path);
        phase = "thunk";
        const result = Reflect.apply(fn,self,args);
        assert.equal(phase,"range",path);
        end();
        return result;
      }});
    }
    assert.equal(script.runInContext(ctx,{timeout:3500}),helper(path) ? true : undefined,path);
    assert.equal(phase,"idle",path);
    assert.equal(cursor,rows.length,path);
    assert.equal(errors.size,rows.filter(r => r.reject).length,path);
    assert.equal(conversions,rows.filter(r => r.options[r.key] === method).length,path);
    assert.equal(records.size,receivers.size,path);
    assert.equal(records.size + errors.size,cursor,path);
    return cursor;
  } finally {
    for (const restore of clean.reverse()) restore();
  }
}
