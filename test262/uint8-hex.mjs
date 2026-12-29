import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, select, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/Uint8Array/fromHex/illegal-characters.js",{"sha256":"1bbccd01622635f9b6720a8385b5765b0d57b10d188c9c060a3301c21e55c4d0","kind":"newInvalid","probes":10,"profile":"uint8Hex"}],
  ["test/built-ins/Uint8Array/fromHex/odd-length-input.js",{"sha256":"e570f3da4f03eeae6254e746b50dbbc1560005b033f1e30c11f7a8e576817b02","kind":"newOdd","probes":1,"profile":"uint8Hex"}],
  ["test/built-ins/Uint8Array/fromHex/results.js",{"sha256":"0462fa53099b8313c2d43861ef2c6efc0e8c26cfca37f63c6093f440c830cfd6","kind":"newRows","probes":44,"profile":"uint8HexArray"}],
  ["test/built-ins/Uint8Array/prototype/setFromHex/illegal-characters.js",{"sha256":"c890d12da08e999654cd14c0cd8049b3625e6d0b2fccb74138fb99cbe5ba571a","kind":"setInvalid","probes":10,"profile":"uint8Hex"}],
  ["test/built-ins/Uint8Array/prototype/setFromHex/results.js",{"sha256":"9fb3eb893a4642a2e3d85a52c68a8886e413d0de7d7b956aec9a80baf83a570e","kind":"setRows","probes":27,"profile":"uint8HexArray"}],
  ["test/built-ins/Uint8Array/prototype/setFromHex/subarray.js",{"sha256":"351b2476b94ebc6daa368c559c3056ccebad86e4abb36b8b880e386ea3ca71cf","kind":"subarray","probes":4,"profile":"uint8HexArray"}],
  ["test/built-ins/Uint8Array/prototype/setFromHex/target-size.js",{"sha256":"fa79b698b96e334b9dcef81131f4b285059c7653d6e77538cdbcb79ac31c0772","kind":"sizes","probes":9,"profile":"uint8HexArray"}],
  ["test/built-ins/Uint8Array/prototype/setFromHex/throws-when-string-length-is-odd.js",{"sha256":"f8b64efe0ac8bb647409b0b1d82bbb409396d71c281f92387a831b87da15d76d","kind":"setOdd","probes":2,"profile":"uint8Hex"}],
  ["test/built-ins/Uint8Array/prototype/setFromHex/writes-up-to-error.js",{"sha256":"c7b751abe2de82929f6e704a2b6c667b8a6de957daf4c218e3746cd3a8d4959f","kind":"prefix","probes":6,"profile":"uint8HexArray"}],
  ["test/built-ins/Uint8Array/prototype/toHex/results.js",{"sha256":"43292187e4695767b64aea755c40fa81b5bc742c9f91e7a169f7f0ed2d9be503","kind":"spell","probes":9,"profile":"uint8Hex"}],
]);

const core = "uint8Hex", array = core+"Array";
const guards = new Map([core,array].map(profile => {
  const helpers = new Map(scripts), includes=[];
  if (profile === array) {
    includes.push("compareArray.js");
    helpers.set("compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d");
  }
  const rows = select(cases,profile);
  const profiles = new Map([[profile,{includes,modes:["sloppy","strict"],flags:[]}]]);
  return [profile,pinned(rows,profiles,helpers)];
}));

export function verifyEval(row,profile,harness) {
  return guards.get(profile)?.verifyEval(row,profile,harness) ?? false;
}

const illegal = ["a.a","aa^","a a","a\ta","a\na","a\fa","a\ra","a\u00a0a","a\u2009a","a\u2028a"];
const pattern = [102,111,111,98,97,114];
const ff = n => Array(n).fill(255);

function rows(kind) {
  const table = [
    ["",[]],["06",[6]],["66",[102]],["066f",[6,111]],["666f",[102,111]],
    ["666F",[102,111]],["666f6f",pattern.slice(0,3)],["666F6f",pattern.slice(0,3)],
    ["666f6f62",pattern.slice(0,4)],["666f6f6261",pattern.slice(0,5)],["666f6f626172",pattern],
  ];
  switch (kind) {
    case "newRows": return table.map(([s,bytes])=>({s,bytes}));
    case "newInvalid": return illegal.map(s=>({s,err:true}));
    case "newOdd": return [{s:"a",err:true}];
    case "spell": return table.filter(([s])=>!s.includes("F")).map(([s,bytes])=>({s,bytes}));
    case "setInvalid": return illegal.map(s=>({s,before:ff(5),bytes:ff(5),err:true}));
    case "setOdd": return [[],[0]].map(before=>({s:"1",before,bytes:before,err:true}));
    case "setRows": return table.filter(([s])=>!s.startsWith("0")).map(([s,xs])=>({
      s,before:ff(8),bytes:[...xs,...ff(8-xs.length)],written:xs.length,
    }));
    case "sizes": return [2,3,4].map(n=>({
      s:"aabbcc",before:ff(n),bytes:[170,187,204,255].slice(0,n),written:Math.min(3,n),
    }));
    case "subarray": return [{s:"aabbcc",before:ff(3),bytes:[170,187,204],written:3,
      base:[255,255,170,187,204,255,255],offset:2}];
    case "prefix": return ["aaa ","aaag","aaa"].map(s=>({
      s,before:ff(5),bytes:s.length===3 ? ff(5) : [170,...ff(4)],err:true,inspect:true,
    }));
    default: assert.fail(kind);
  }
}

function sequence(path,actual,expected) {
  assert.equal(actual.length,expected.length,path);
  for (const [i,x] of expected.entries()) assert.equal(actual[i],x,path);
}

function table(ctx,path,kind) {
  const list = rows(kind);
  const op = kind==="spell" ? "toHex" : kind.startsWith("new") ? "fromHex" : "setFromHex";
  const claims = [];
  const same = x => claims.push(["sameValue",x]);
  const compare = x => claims.push(["compareArray",x]);
  for (const row of list) {
    if (row.err) {
      claims.push(["throws",ctx.SyntaxError]);
      if (row.inspect) compare(row.bytes);
    } else if (op==="fromHex") {
      same(ctx.Uint8Array.prototype);
      same(row.bytes.length);
      same(row.bytes.length);
      compare(row.bytes);
    } else if (op==="setFromHex") {
      same(2*row.written);
      same(row.written);
      compare(row.bytes);
      if (row.base) compare(row.base);
    } else same(row.s);
  }
  return {list,op,claims};
}

function capture(ctx,path,spec,instrument) {
  const {list,op,claims} = table(ctx,path,spec.kind);
  assert.equal(claims.length,spec.probes,path);
  const seen = new WeakSet();
  let calls=0, probes=0, throwing=false;

  for (const key of ["sameValue","compareArray","throws"]) {
    if (typeof ctx.assert[key] !== "function") continue;
    ctx.assert[key] = new Proxy(ctx.assert[key],{apply(fn,self,args) {
      const [name,value] = claims[probes++] ?? [];
      assert.equal(key,name,path);
      assert.ok(args.length===2 || args.length===3,path);
      if (args.length===3) assert.equal(typeof args[2],"string",path);
      if (name==="compareArray") {
        assert.equal(Object.getPrototypeOf(args[0]),ctx.Uint8Array.prototype,path);
        sequence(path,args[0],value);
        sequence(path,args[1],value);
      } else if (name==="sameValue") {
        assert.equal(args[0],value,path);
        assert.equal(args[1],value,path);
      } else {
        assert.equal(throwing,false,path);
        assert.equal(args[0],value,path);
        throwing = true;
      }
      const before = calls;
      const answer = Reflect.apply(fn,self,args);
      if (instrument && throwing) assert.equal(calls,before+1,path);
      throwing = false;
      assert.equal(answer,undefined,path);
      return answer;
    }});
  }
  if (instrument) {
    const owner = op==="fromHex" ? ctx.Uint8Array : ctx.Uint8Array.prototype;
    const original = Object.getOwnPropertyDescriptor(owner,op);
    function bytes(x,expected,offset=0,base=expected) {
      assert.equal(Object.getPrototypeOf(x),ctx.Uint8Array.prototype,path);
      assert.equal(Object.getPrototypeOf(x.buffer),ctx.ArrayBuffer.prototype,path);
      assert.equal(x.buffer.detached,false,path);
      assert.equal(x.buffer.resizable,false,path);
      assert.equal(x.buffer.byteLength,base.length,path);
      assert.equal(x.byteOffset,offset,path);
      assert.equal(x.byteLength,expected.length,path);
      sequence(path,x,expected);
      sequence(path,new ctx.Uint8Array(x.buffer),base);
    }
    function fresh(x) {
      assert.ok(!seen.has(x),path);
      seen.add(x);
    }
    Object.defineProperty(owner,op,{...original,value:new Proxy(original.value,{apply(fn,self,args) {
      const row = list[calls++];
      assert.ok(row,path);
      assert.equal(Boolean(row.err),throwing,path);
      assert.equal(args.length,op==="toHex" ? 0 : 1,path);
      if (op!=="toHex") assert.equal(args[0],row.s,path);
      if (op==="fromHex") assert.equal(self,ctx.Uint8Array,path);
      else {
        fresh(self);
        fresh(self.buffer);
        if (op==="toHex") bytes(self,row.bytes);
        else bytes(self,row.before,row.offset,row.base ? ff(row.base.length) : row.before);
      }
      let result, error;
      try { result = Reflect.apply(fn,self,args); }
      catch (err) { error = err; }
      if (op==="setFromHex") {
        bytes(self,row.bytes,row.offset,row.base);
        if (row.base) {
          assert.equal(self,ctx.subarray,path);
          assert.equal(self.buffer,ctx.base.buffer,path);
          bytes(ctx.base,row.base);
        }
      }
      if (row.err) {
        assert.equal(error?.constructor,ctx.SyntaxError,path);
        assert.equal(Object.getPrototypeOf(error),ctx.SyntaxError.prototype,path);
        fresh(error);
        throw error;
      }
      assert.equal(error,undefined,path);
      if (op==="toHex") {
        assert.equal(result,row.s,path);
        bytes(self,row.bytes);
      } else if (op==="fromHex") {
        fresh(result);
        fresh(result.buffer);
        bytes(result,row.bytes);
      } else {
        fresh(result);
        assert.equal(Object.getPrototypeOf(result),ctx.Object.prototype,path);
        sequence(path,Reflect.ownKeys(result),["read","written"]);
        for (const [key,value] of [["read",2*row.written],["written",row.written]]) {
          assert.deepEqual(Object.getOwnPropertyDescriptor(result,key),
            {value,configurable:true,enumerable:true,writable:true},path);
        }
      }
      return result;
    }})});
  }
  return answer => {
    assert.equal(answer,undefined,path);
    assert.equal(probes,spec.probes,path);
    assert.equal(calls,instrument ? list.length : 0,path);
    assert.equal(throwing,false,path);
  };
}

function monitor(ctx,row,mode,spec,source) {
  const guard = guards.get(spec.profile);
  guard.requireSource(row,spec,source);
  const finish = capture(ctx,row.path,spec,false);
  return result => {
    finish(result);
    guard.trace(row,mode,spec,source,other => capture(other,row.path,spec,true));
  };
}

export const uint8Hex = makeObserver(select(cases,core),monitor);
export const uint8HexArray = makeObserver(select(cases,array),monitor);
