import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, select, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/Uint8Array/fromBase64/alphabet.js",{"sha256":"3f1fc0abd2cbbc1b0835b3e7dcf163d7d3bc23d405743ff8ca7bcdbcf0f46a83","kind":"newAlpha","probes":6,"profile":"uint8DecodeArray","calls":6}],
  ["test/built-ins/Uint8Array/fromBase64/illegal-characters.js",{"sha256":"50aa92493aa2ffeeac57199a0105445041316ab55aae4f1932c99fd6424ea040","kind":"newBad","probes":8,"profile":"uint8Decode","calls":8}],
  ["test/built-ins/Uint8Array/fromBase64/last-chunk-handling.js",{"sha256":"cf312a3c1726cea01a1c3bba7560efad45dcd83a5f0f065860071c6744f644ce","kind":"newTails","probes":24,"profile":"uint8DecodeArray","calls":24}],
  ["test/built-ins/Uint8Array/fromBase64/last-chunk-invalid.js",{"sha256":"158b3fddc341dad2e7b48bab7cfc599b36be708b2ce8a904bfeab408e52cbfe7","kind":"newMalformed","probes":118,"profile":"uint8DecodeArray","calls":118}],
  ["test/built-ins/Uint8Array/fromBase64/results.js",{"sha256":"09de031d6e827f906d6b70adb7e7c63879622fadf38a48bea6952205ab7002cd","kind":"newRows","probes":28,"profile":"uint8DecodeArray","calls":7}],
  ["test/built-ins/Uint8Array/fromBase64/whitespace.js",{"sha256":"df25fdbe0b2c64a8983b5626aff412c880d203de94cc1a34097f4e2ddefd712a","kind":"newSpaces","probes":15,"profile":"uint8DecodeArray","calls":5}],
  ["test/built-ins/Uint8Array/prototype/setFromBase64/alphabet.js",{"sha256":"e9bdd0b39ba6596d80171901749e926e5e0407c093c41fee2e42502567295f13","kind":"setAlpha","probes":12,"profile":"uint8DecodeArray","calls":6}],
  ["test/built-ins/Uint8Array/prototype/setFromBase64/illegal-characters.js",{"sha256":"ce90f3449043758bb39ca528b1abf1cf5ffa95a9a6eb2ea8b3be52395937899a","kind":"setBad","probes":8,"profile":"uint8Decode","calls":8}],
  ["test/built-ins/Uint8Array/prototype/setFromBase64/last-chunk-handling.js",{"sha256":"1fc3de784f37df60eb410c69c433cf5f79b95f70e9a5aded90fa3954368af224","kind":"setTails","probes":52,"profile":"uint8DecodeArray","calls":24}],
  ["test/built-ins/Uint8Array/prototype/setFromBase64/results.js",{"sha256":"49bd4344bdb2f13489829cd1ea92f03329bd11a22ae45a10a3139bf9fc67424a","kind":"setRows","probes":21,"profile":"uint8DecodeArray","calls":7}],
  ["test/built-ins/Uint8Array/prototype/setFromBase64/subarray.js",{"sha256":"fd0fd01827f2438cf443752ae14c132d46dc382b3250d438f83aa8c668612ea0","kind":"subarray","probes":4,"profile":"uint8DecodeArray","calls":1}],
  ["test/built-ins/Uint8Array/prototype/setFromBase64/target-size.js",{"sha256":"646f826c39f8651da4b46939164bfaeaf2269498b42826626b1ac295d62b4a11","kind":"sizes","probes":24,"profile":"uint8DecodeArray","calls":8}],
  ["test/built-ins/Uint8Array/prototype/setFromBase64/whitespace.js",{"sha256":"9f0c5a617c5c33de53724b7df854644c4ff6e053c3c2d403058eb11a4fdc182a","kind":"setSpaces","probes":15,"profile":"uint8DecodeArray","calls":5}],
  ["test/built-ins/Uint8Array/prototype/setFromBase64/writes-up-to-error.js",{"sha256":"c1f06229af8b358201443040644db1c219028dcce782247a23fd52c5d8c83ebf","kind":"prefix","probes":6,"profile":"uint8DecodeArray","calls":3}],
]);

const core = "uint8Decode", array = core+"Array";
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

export function permitsEval(row,profile) {
  return guards.get(profile)?.permitsEval(row,profile) ?? false;
}

const ff = n => Array(n).fill(255);
const sample = [102,111,111,98,97,114];
const vectors = ["","Zg==","Zm8=","Zm9v","Zm9vYg==","Zm9vYmE=","Zm9vYmFy"];
const stop = "stop-before-partial";
const handling = name => name===undefined ? undefined : {lastChunkHandling:name};
const trimmed = n => sample.slice(0,n);
const irregular = ["Zm.9v","Zm9v^","Zg==&","Z\u2212==","Z\uff0b==",
  "Zg\u00a0==","Zg\u2009==","Zg\u2028=="];
const prefix = [101,120,97], full = [...prefix,102];
const controls = [" ","\t","\n","\f","\r"];

function rows(kind) {
  const into = !kind.startsWith("new");
  function test(s,size,bytes,opts,err=false,read=s.length) {
    if(!into) return {s,opts,bytes,err};
    return {s,opts,before:ff(size),bytes:[...bytes,...ff(size-bytes.length)],
      err,read,written:bytes.length};
  }
  switch(kind) {
    case "newAlpha": case "setAlpha": {
      const std = {alphabet:"base64"}, url={alphabet:"base64url"};
      return [["x+/y"],["x+/y",std],["x+/y",url,true],
        ["x-_y",url],["x-_y",undefined,true],["x-_y",std,true]]
        .map(([s,opt,err])=>test(s,4,err ? [] : [199,239,242],opt,err));
    }
    case "newBad": case "setBad":
      return irregular.map((s,i)=>test(s,5,i===1 ? trimmed(3) : [],undefined,true));
    case "newSpaces": case "setSpaces":
      return controls.map(sep=>test("Z"+sep+"g==",3,[102]));
    case "newRows": case "setRows":
      return vectors.map((s,i)=>test(s,8,trimmed(i)));
    case "newTails": case "setTails":
      return ["Zg==","Zg","Zh==","Zh","Zg=","Zg==="].flatMap(tail=>
        [undefined,"loose",stop,"strict"].map(mode=>{
          const s="ZXhh"+tail;
          const drop=mode===stop && tail.length<4;
          const error=tail.length>4 || (tail.length===3 && !drop) ||
            (mode==="strict" && tail!=="Zg==");
          return test(s,6,error||drop ? prefix : full,handling(mode),error,drop ? 4 : s.length);
        }));
    case "newMalformed": {
      const retained=[0,16,131], modes=[undefined,"loose","strict",stop];
      const run = s=>modes.map(mode=>test(s,0,s.startsWith("ABCD")?retained:[],
        handling(mode),mode!==stop));
      const bad=["","A","AA","AAA","AAAA","AAAAA"].flatMap((a,i)=>
        [1,2,3,4,5].filter(p=>i===2 ? p>=4 : i===3 ? p>=2 : true).map(p=>a+"=".repeat(p)));
      return [...run("A"),...run("ABCDA"),...run("AA="),
        test("aQ=",0,[],handling(stop)),test("ABCDAA=",0,retained,handling(stop)),
        ...bad.flatMap(s=>modes.map(mode=>test(s,0,[],handling(mode),true)))];
    }
    case "subarray":
      return [{...test(vectors[6],3,trimmed(3),undefined,false,4),
        offset:2,base:[255,255,...trimmed(3),255,255]}];
    case "sizes":
      return [[6,5,3,4],[5,4,3,4],[6,6,6,8],[5,5,5,8],[5,5,5,7],[5,5,5,8,stop],
        [5,5,3,4,stop],[6,7,6,8]].map(([v,n,take,read,last],i)=>
        test(i===4||i===6 ? vectors[v].slice(0,-1) : vectors[v],n,trimmed(take),
             handling(last),false,read));
    case "prefix":
      return ["MjYyZm.9v","MjYyZg","MjYyZg==="].map((s,i)=>({
        ...test(s,5,[50,54,50],handling(i===1?"strict":undefined),true),inspect:true}));
    default: assert.fail(kind);
  }
}

function sequence(path,actual,expected) {
  assert.equal(actual.length,expected.length,path);
  for (const [i,x] of expected.entries()) assert.equal(actual[i],x,path);
}

function table(ctx,path,kind) {
  const list = rows(kind);
  const op = kind.startsWith("new") ? "fromBase64" : "setFromBase64";
  const claims = [];
  const same = x => claims.push(["sameValue",x]);
  const compare = x => claims.push(["compareArray",x]);
  for (const row of list) {
    if (row.err) {
      claims.push(["throws",ctx.SyntaxError]);
      if (row.inspect) compare(row.bytes);
    } else if (op==="fromBase64") {
      if (kind==="newRows") same(ctx.Uint8Array.prototype);
      if (kind==="newRows"||kind==="newSpaces") {
        same(row.bytes.length);
        same(row.bytes.length);
      }
      compare(row.bytes);
    } else {
      same(row.read);
      same(row.written);
      compare(row.bytes);
      if (row.base) compare(row.base);
    }
  }
  return {list,op,claims};
}

function capture(ctx,path,spec,instrument) {
  const {list,op,claims} = table(ctx,path,spec.kind);
  assert.equal(claims.length,spec.probes,path);
  assert.equal(list.length,spec.calls,path);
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
    const owner = op==="fromBase64" ? ctx.Uint8Array : ctx.Uint8Array.prototype;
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
      assert.equal(args.length,row.opts ? 2 : 1,path);
      assert.equal(args[0],row.s,path);
      if (row.opts) {
        assert.equal(Object.getPrototypeOf(args[1]),ctx.Object.prototype,path);
        assert.deepEqual({...args[1]},row.opts,path);
      }
      if (op==="fromBase64") assert.equal(self,ctx.Uint8Array,path);
      else {
        fresh(self);
        fresh(self.buffer);
        bytes(self,row.before,row.offset,row.base ? ff(row.base.length) : row.before);
      }
      let result, error;
      try { result = Reflect.apply(fn,self,args); }
      catch (err) { error = err; }
      if (op==="setFromBase64") {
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
      if (op==="fromBase64") {
        fresh(result);
        fresh(result.buffer);
        bytes(result,row.bytes);
      } else {
        fresh(result);
        assert.equal(Object.getPrototypeOf(result),ctx.Object.prototype,path);
        sequence(path,Reflect.ownKeys(result),["read","written"]);
        for (const [key,value] of [["read",row.read],["written",row.written]]) {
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

export const uint8Decode = makeObserver(select(cases,core),monitor);
export const uint8DecodeArray = makeObserver(select(cases,array),monitor);
