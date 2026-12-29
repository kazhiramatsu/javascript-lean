import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const prefix = "test/built-ins/TypedArray/prototype/join/";
const normal = prefix + "result-from-tostring-on-each-value.js";
const custom = prefix + "custom-separator-result-from-tostring-on-each-value.js";
const hashes = new Map([
  [normal,"fb06226c06665d0b4621c15055160de80a3a632c6dd37ce725e7d903932005b3"],
  [custom,"2311588dce7c741cff7246cd5f05f2dc5a721c8785b02a37ba594a88de9d9574"],
]);
const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
]);

export const typedJoinFormatPaths = Array.from(hashes.keys());
export function typedJoinFormatProfile(path) {
  if (hashes.has(path)) return "typedJoinFormat";
}
export function validateTypedJoinFormat(row,profile) {
  const {path} = row;
  assert.equal(profile,"typedJoinFormat",path);
  assert.equal(profile,typedJoinFormatProfile(path),path);
  assert.equal(row.sha256,hashes.get(path),path);
  assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.features,row.includes,row.harness],
    ["positive",null,["sloppy","strict"],[],["TypedArray"],["testTypedArray.js"],
      Array.from(helpers.keys())],path);
}

const raw = [-2,Infinity,NaN,-Infinity,0.6,9007199254740992];
const args = [",",undefined,null,",,",0,""," a b c ",
  {own:[],label:"[object Object]",trace:["toString","toString","valueOf","toString"]},
  {own:["toString"],label:"foo",trace:["toString","toString","valueOf","toString"]},
  {own:["toString","valueOf"],label:"bar",trace:["valueOf","valueOf","valueOf"]},
  true,false,1,0];

function watch(ctx,value,model,path) {
  const events = [], undo = [];
  if (model !== null && typeof model === "object") {
    assert.equal(Object.getPrototypeOf(value),ctx.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(value),model.own,path);
    if (model.own.length === 2) assert.equal(value.toString,undefined,path);
    for (const name of ["valueOf","toString"]) {
      const fn = value[name];
      if (fn === undefined) continue;
      const desc = Object.getOwnPropertyDescriptor(value,name);
      Object.defineProperty(value,name,{configurable:true,writable:true,value:new Proxy(fn,{
        apply(target,self,inputs) {
          assert.equal(self,value,path);
          assert.equal(inputs.length,0,path);
          events.push(name);
          const result = Reflect.apply(target,self,inputs);
          assert.equal(result,name === "valueOf" && model.own.length !== 2 ? value : model.label,path);
          return result;
        }
      })});
      undo.push(() => desc ? Object.defineProperty(value,name,desc) : Reflect.deleteProperty(value,name));
    }
    return {events,undo,label:model.label,sep:model.label,order:model.trace};
  }
  assert.equal(value,model,path);
  return {events,undo,label:String(model),sep:model === undefined ? "," : String(model),order:[]};
}

// The first realm runs the original unchanged. In this second realm
// observe each explicit Number.prototype.toString, then compare the
// strings at both join boundaries and after message conversion.
function observe(ctx,path) {
  const roster = factoryRoster(ctx,false);
  const rows = path === custom ? args : [undefined];
  const labels = new Map();
  const seen = new Set();
  let helpers = 0, visits = 0, s;
  function expect(stage) { assert.equal(s?.stage,stage,path); }
  ctx.Number.prototype.toString = new Proxy(ctx.Number.prototype.toString,{
    apply(fn,self,inputs) {
      if (s?.stage !== "element") return Reflect.apply(fn,self,inputs);
      assert.equal(inputs.length,0,path);
      assert.equal(self,s.cells[s.k],path);
      const word = Reflect.apply(fn,self,inputs);
      assert.equal(typeof word,"string",path);
      assert.ok(word.length <= 128,path);
      if (labels.has(self)) assert.equal(word,labels.get(self),path);
      labels.set(self,word);
      s.text.push(word);
      s.stage = "rendered";
      return word;
    }
  });
  ctx.Array.prototype.map = new Proxy(ctx.Array.prototype.map,{
    apply(fn,self,inputs) {
      if (!s || self !== ctx.arr) return Reflect.apply(fn,self,inputs);
      expect("map");
      assert.equal(inputs.length,1,path);
      assert.deepEqual(Array.from(self),raw,path);
      s.k = 0;
      s.text = [];
      s.stage = "callback";
      const callback = new Proxy(inputs[0],{
        apply(body,receiver,params) {
          expect("callback");
          assert.equal(receiver,undefined,path);
          assert.equal(params.length,3,path);
          assert.equal(params[0],raw[s.k],path);
          assert.equal(params[1],s.k,path);
          assert.equal(params[2],self,path);
          s.stage = "element";
          const out = Reflect.apply(body,receiver,params);
          expect("rendered");
          assert.equal(out,s.text[s.k++],path);
          s.stage = "callback";
          return out;
        }
      });
      const mapped = Reflect.apply(fn,self,[callback]);
      assert.equal(s.k,s.cells.length,path);
      assert.deepEqual(Array.from(mapped),s.text,path);
      assert.equal(Object.getPrototypeOf(mapped),ctx.Array.prototype,path);
      s.output = mapped;
      s.stage = "ordinary";
      return mapped;
    }
  });
  ctx.Array.prototype.join = new Proxy(ctx.Array.prototype.join,{
    apply(fn,self,inputs) {
      if (!s || self !== s.output) return Reflect.apply(fn,self,inputs);
      expect("ordinary");
      assert.equal(inputs.length,path === custom ? 1 : 0,path);
      s.arg = inputs[0];
      const w = watch(ctx,s.arg,rows[s.row],path);
      s.watch = w;
      const expected = Reflect.apply(fn,self,inputs);
      assert.deepEqual(w.events,w.order.slice(0,1),path);
      assert.equal(expected,s.text.join(w.sep),path);
      s.answer = expected;
      s.stage = "typed";
      return expected;
    }
  });
  ctx.TypedArray.prototype.join = new Proxy(ctx.TypedArray.prototype.join,{
    apply(fn,self,inputs) {
      expect("typed");
      assert.equal(inputs.length,path === custom ? 1 : 0,path);
      assert.equal(inputs[0],s.arg,path);
      assert.equal(self,s.view,path);
      assert.deepEqual(Array.from(self),s.cells,path);
      const result = Reflect.apply(fn,self,inputs);
      assert.deepEqual(s.watch.events,s.watch.order.slice(0,2),path);
      assert.equal(result,s.answer,path);
      s.stage = "assert";
      return result;
    }
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,inputs) {
      expect("assert");
      const {events,order,label,undo} = s.watch;
      assert.deepEqual(events,order,path);
      for (const restore of undo) restore();
      const expected = [s.answer,s.answer];
      if (s.row !== 0) expected.push("using: "+label);
      assert.deepEqual(Array.from(inputs),expected,path);
      s.row++;
      s.stage = "map";
      return Reflect.apply(fn,self,inputs);
    }
  });
  ctx.testWithTypedArrayConstructors = new Proxy(ctx.testWithTypedArrayConstructors,{
    apply(fn,self,inputs) {
      assert.equal(helpers++,0,path);
      assert.equal(inputs.length,1,path);
      const cb = new Proxy(inputs[0],{
        apply(body,receiver,pair) {
          assert.equal(s,undefined,path);
          const {ctor:C,name} = roster[visits++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],C,path);
          assert.equal(pair[1].name,name,path);
          const Host = globalThis[C.name];
          s = {row:0,stage:"input",cells:Array.from(new Host(raw))};
          const make = new Proxy(pair[1],{
            apply(factory,that,items) {
              expect("input");
              assert.equal(items.length,1,path);
              assert.equal(items[0],ctx.arr,path);
              assert.deepEqual(Array.from(items[0]),raw,path);
              s.arg = Reflect.apply(factory,that,items);
              s.stage = "construct";
              return s.arg;
            }
          });
          const ctor = new Proxy(C,{
            construct(target,items,newTarget) {
              expect("construct");
              assert.equal(items.length,1,path);
              assert.equal(items[0],s.arg,path);
              const view = Reflect.construct(target,items,newTarget);
              assert.equal(Object.getPrototypeOf(view),C.prototype,path);
              assert.deepEqual(Array.from(view),s.cells,path);
              assert.ok(!seen.has(view.buffer),path);
              seen.add(view.buffer);
              s.view = view;
              s.stage = "map";
              return view;
            }
          });
          const result = Reflect.apply(body,receiver,[ctor,make]);
          expect("map");
          assert.equal(s.row,rows.length,path);
          assert.deepEqual(Array.from(s.view),s.cells,path);
          s = undefined;
          return result;
        }
      });
      return Reflect.apply(fn,self,[cb]);
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(s,undefined,path);
    assert.deepEqual([helpers,visits,seen.size],[1,roster.length,roster.length],path);
    assert.ok(["9007199254740992","9007199254740993"].includes(labels.get(2**53)),path);
    assert.equal(labels.get(NaN),"NaN",path);
    assert.equal(labels.get(0),"0",path);
    assert.equal(labels.get(1),"1",path);
  };
}

function fresh(row,harness) {
  const ctx = scriptContext();
  for (const name of row.harness)
    new Script(harness.get(name),{filename:name}).runInContext(ctx,{timeout:1000});
  return ctx;
}

export function observeTypedJoinFormat({row,source,profile},harness) {
  validateTypedJoinFormat(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const [name,digest] of helpers) assert.equal(sha256(harness.get(name)),digest,name);
  for (const mode of row.modes) {
    const raw = (mode === "strict" ? '"use strict";\n' : "") + source;
    const script = new Script(raw,{filename:row.path});
    const run = ctx => script.runInContext(ctx,{timeout:1000});
    assert.equal(run(fresh(row,harness)),undefined,row.path);
    const ctx = fresh(row,harness);
    const check = observe(ctx,row.path);
    check(run(ctx));
  }
  return row.modes.length;
}
