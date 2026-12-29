import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { sha256 } from "./inventory.mjs";

const directory = "test/built-ins/Array/prototype/toLocaleString/";
const cases = new Map([
  [directory+"S15.4.4.3_A1_T1.js",["arrayLocaleElements","a23f0e9668bd18a67a375cb70b878e1977e9bae5afc67812d8c6ba50090214ae"]],
  [directory+"S15.4.4.3_A3_T1.js",["arrayLocaleElements","4ac1617b362e45598f5fb6e0b6040b87cb9768b2b55b45bbd6185a1dca13f40d"]],
  [directory+"primitive_this_value.js",["arrayLocaleStrict","616a7b9c91272c02e23e048d9f2178f9b9a8fb3a3d2cc43993488bc501c8e12c"]],
  [directory+"primitive_this_value_getter.js",["arrayLocaleStrict","bb0ab6e1abb9436514f510c89e862427e0ff5d483a5e18215379a3890d06e375"]],
  [directory+"invoke-element-tolocalestring.js",["arrayLocaleArgs","f62a6119049a2e27d516ebcca86efbe76867a2dd66830c35eedb102cadeeb02d"]],
]);
const pinned = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
]);

export function arrayLocaleArgsProfile(path) {
  if (cases.get(path)?.[0] === "arrayLocaleArgs") return "arrayLocaleArgs";
}

export function validateArrayLocale(row,profile) {
  const {path} = row;
  assert.ok(cases.has(path),path);
  assert.deepEqual([profile,row.sha256],cases.get(path),path);
  const strict = profile === "arrayLocaleStrict";
  const includes = profile === "arrayLocaleArgs" ? ["compareArray.js"] : [];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,strict ? ["onlyStrict"] : [],strict ? ["strict"] : ["sloppy","strict"],
      [],includes,["assert.js","sta.js",...includes]],path);
}

function validate(row,source,harness,profile) {
  validateArrayLocale(row,profile);
  const {path} = row;
  assert.equal(sha256(source),row.sha256,path);
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),pinned.get(name),name);
}

function wrap(holder,key,apply) {
  const original = holder[key];
  holder[key] = new Proxy(original,{apply});
}

function separator(ctx,path) {
  const sep = new Script("['',''].toLocaleString()").runInContext(ctx,{timeout:1000});
  assert.equal(typeof sep,"string",path);
  return sep;
}

function parameters(args,path) {
  if (args.length !== 0) assert.deepEqual(Array.from(args),[undefined,undefined],path);
}

function count(ctx,path,sep) {
  const inherited = path.endsWith("_A3_T1.js");
  const sequence = inherited ? [true,true] : [undefined,true,null,true,true];
  const expected = inherited ? 2 : 3;
  const parts = sequence.map(x => x ? "undefined" : "");
  const units = 9*expected+(sequence.length-1)*sep.length;
  assert.ok(Number.isSafeInteger(units),path);
  let seen = 0, called = false;
  wrap(ctx.Array.prototype,"toLocaleString",(fn,self,args) => {
    assert.equal(called,false,path);
    called = true;
    assert.equal(args.length,0,path);
    assert.equal(self,inherited ? ctx.x : ctx.arr,path);
    assert.equal(Object.getPrototypeOf(self),ctx.Array.prototype,path);
    assert.equal(self.length,sequence.length,path);
    assert.equal(ctx.n,0,path);
    if (inherited) {
      assert.equal(ctx.Array.prototype.length,2,path);
      assert.equal(ctx.Array.prototype[1],ctx.obj,path);
      assert.equal(Object.hasOwn(self,1),false,path);
    }
    for (const [i,x] of sequence.entries()) {
      assert.equal(self[i],x ? ctx.obj : x,path);
      assert.equal(Object.hasOwn(self,i),!(inherited && i === 1),path);
    }
    wrap(ctx.obj,"toLocaleString",(f,that,values) => {
      assert.equal(that,ctx.obj,path);
      parameters(values,path);
      assert.equal(ctx.n,seen,path);
      const out = Reflect.apply(f,that,values);
      assert.equal(out,undefined,path);
      assert.equal(ctx.n,++seen,path);
      return out;
    });
    const out = Reflect.apply(fn,self,args);
    assert.equal(out,parts.join(sep),path);
    assert.equal(out.length,units,path);
    return out;
  });
  return () => assert.deepEqual([called,seen,ctx.n],[true,expected,expected],path);
}

function boolean(ctx,path,sep) {
  const getter = path.endsWith("_getter.js");
  assert.ok(Number.isSafeInteger(14+sep.length),path);
  const answer = "boolean"+sep+"boolean";
  const callbacks = [];
  const closures = new Set();
  const holder = ctx.Boolean.prototype;
  let phase = 0;
  function method(fn,self,args) {
    assert.equal(args.length,0,path);
    assert.equal(typeof self,"boolean",path);
    callbacks.push(["call",self]);
    const out = Reflect.apply(fn,self,args);
    assert.equal(out,"boolean",path);
    return out;
  }
  function install() {
    if (getter) {
      const desc = Object.getOwnPropertyDescriptor(holder,"toString");
      assert.equal(desc.set,undefined,path);
      Object.defineProperty(holder,"toString",{get:new Proxy(desc.get,{
        apply(fn,self,args) {
          assert.equal(args.length,0,path);
          assert.equal(typeof self,"boolean",path);
          callbacks.push(["get",self]);
          const closure = Reflect.apply(fn,self,args);
          assert.equal(typeof closure,"function",path);
          assert.ok(!closures.has(closure),path);
          closures.add(closure);
          return new Proxy(closure,{apply:method});
        }
      })});
    } else wrap(holder,"toString",method);
    wrap(ctx.Object.prototype,"toLocaleString",(fn,self,args) => {
      parameters(args,path);
      callbacks.push(["outer",self]);
      return Reflect.apply(fn,self,args);
    });
  }
  wrap(ctx.Array.prototype,"toLocaleString",(fn,self,args) => {
    assert.equal(args.length,0,path);
    assert.equal(Object.getPrototypeOf(self),ctx.Array.prototype,path);
    if (phase++ === 0) {
      assert.deepEqual(Array.from(self),["",""],path);
      const out = Reflect.apply(fn,self,args);
      assert.equal(out,sep,path);
      return out;
    }
    assert.equal(phase,2,path);
    assert.deepEqual(Array.from(self),[true,false],path);
    install();
    const out = Reflect.apply(fn,self,args);
    assert.equal(out,answer,path);
    return out;
  });
  wrap(ctx.assert,"sameValue",(fn,self,args) => {
    assert.equal(phase++,2,path);
    assert.deepEqual(Array.from(args),[answer,answer],path);
    return Reflect.apply(fn,self,args);
  });
  return () => {
    assert.equal(phase,3,path);
    const events = [true,false].flatMap(b => getter ?
      [["outer",b],["get",b],["call",b]] : [["outer",b],["call",b]]);
    assert.deepEqual(callbacks,events,path);
    assert.equal(closures.size,getter ? 2 : 0,path);
  };
}

// Multi-element diagnostics. Replay the exact text before adding hooks.
// Only host feasibility of the separator length is required here.
export function observeArrayLocale({row,source,profile},harness) {
  const {path} = row;
  validate(row,source,harness,profile);
  assert.notEqual(profile,"arrayLocaleArgs",path);
  const strict = profile === "arrayLocaleStrict";
  function fresh() {
    const ctx = scriptContext();
    for (const name of row.harness)
      new Script(harness.get(name),{filename:name}).runInContext(ctx,{timeout:1000});
    return ctx;
  }
  for (const mode of row.modes) {
    const raw = (mode === "strict" ? '"use strict";\n' : "") + source;
    const script = new Script(raw,{filename:path});
    const direct = fresh();
    assert.equal(script.runInContext(direct,{timeout:1000}),undefined,path);
    const sep = separator(direct,path);
    if (strict) assert.equal(direct.listSeparator,sep,path);
    else assert.equal(direct.n,path.endsWith("_A3_T1.js") ? 2 : 3,path);
    const ctx = fresh();
    assert.equal(separator(ctx,path),sep,path);
    const check = (strict ? boolean : count)(ctx,path,sep);
    assert.equal(script.runInContext(ctx,{timeout:1000}),undefined,path);
    check();
  }
  return row.modes.length;
}

// Always one element. Intl implementations take only the two nullish
// loops. The no-Intl branch additionally passes no arguments to the spy.
export function arrayLocaleArgsPlan(row,source,harness,profile) {
  validate(row,source,harness,profile);
  const {path} = row;
  assert.equal(profile,"arrayLocaleArgs",path);
  return ctx => {
    const intl = typeof ctx.Intl === "object";
    const observed = [];
    const spies = new Set();
    let sentinel;
    let same = 0, comparisons = 0;
    wrap(ctx.Array.prototype,"toLocaleString",(fn,self,args) => {
      const which = Math.floor(observed.length / 8);
      assert.equal(observed.length,same,path);
      assert.equal(Object.getPrototypeOf(self),ctx.Array.prototype,path);
      assert.equal(self.length,1,path);
      assert.equal(Object.hasOwn(self,0),true,path);
      if (which < 2) assert.equal(self[0],which === 0 ? undefined : null,path);
      else {
        assert.ok(which === 2 && !intl,path);
        const spy = self[0];
        assert.ok(!spies.has(spy),path);
        spies.add(spy);
        wrap(spy,"toLocaleString",(method,that,params) => {
          assert.equal(that,spy,path);
          assert.equal(params.length,0,path);
          return Reflect.apply(method,that,params);
        });
      }
      for (const x of args) if (typeof x === "object" && x !== null) {
        if (!sentinel) {
          sentinel = x;
          wrap(sentinel,"toString",() => assert.fail("unexpected locale coercion"));
        }
        assert.equal(x,sentinel,path);
      }
      observed.push(Array.from(args));
      const out = Reflect.apply(fn,self,args);
      assert.equal(out,which < 2 ? "" : "ok",path);
      return out;
    });
    wrap(ctx.assert,"sameValue",(fn,self,args) => {
      const value = same < 16 ? "" : "ok";
      assert.equal(++same,observed.length,path);
      assert.equal(args[0],value,path);
      assert.equal(args[1],value,path);
      assert.equal(args.length,value ? 2 : 3,path);
      return Reflect.apply(fn,self,args);
    });
    wrap(ctx.assert,"compareArray",(fn,self,args) => {
      assert.ok(!intl && same >= 16,path);
      assert.equal(args.length,3,path);
      assert.deepEqual(Array.from(args[0]),[],path);
      assert.deepEqual(Array.from(args[1]),[],path);
      comparisons++;
      return Reflect.apply(fn,self,args);
    });
    return completion => {
      assert.equal(completion,undefined,path);
      const unique = new Script("unique").runInContext(ctx,{timeout:1000});
      assert.equal(unique,sentinel,path);
      const table = [[],[undefined],["ar"],[unique],[undefined,unique],["zh",unique],
        [unique,unique],[unique,unique,unique]];
      assert.equal(same,intl ? 16 : 24,path);
      assert.equal(comparisons,intl ? 0 : 8,path);
      assert.equal(spies.size,comparisons,path);
      assert.equal(observed.length,same,path);
      for (const [i,values] of observed.entries()) {
        const want = table[i%8];
        assert.equal(values.length,want.length,path);
        for (const [k,x] of values.entries()) assert.equal(x,want[k],path);
      }
    };
  };
}
