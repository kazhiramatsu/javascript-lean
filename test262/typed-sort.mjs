import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
]);

const directory = /^test\/built-ins\/TypedArray\/prototype\/sort\/(BigInt\/)?([a-z-]+)\.js$/;
const profiles = new Map([
  ["return-same-instance","typedSort"],
  ["comparefn-is-undefined","typedSortExplicit"],
  ["sorted-values-nan","typedSort"],
  ["sorted-values","typedSortValues"],
]);

function script(path) {
  const parts = directory.exec(path);
  if (!parts) return;
  const [,family,name] = parts, big = !!family;
  const profile = profiles.get(name);
  if (!profile || (big && name === "sorted-values-nan")) return;
  return {big,name,profile};
}

export function typedSortProfile(path) {
  return script(path)?.profile;
}

export function typedSortMetadata(row,profile) {
  const spec = script(row.path);
  assert.ok(profile && profile === spec?.profile,row.path);
  const includes = ["testTypedArray.js"], features = ["TypedArray"];
  if (spec.big) features[profile === "typedSortExplicit" ? "push" : "unshift"]("BigInt");
  if (profile === "typedSortExplicit") includes.unshift("compareArray.js");
  if (profile === "typedSortValues") includes.push("compareArray.js");
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,includes,["assert.js","sta.js",...includes]],row.path);
}

export function typedSortPlan(row,source,harness,profile) {
  typedSortMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),helpers.get(name),name);
  const spec = script(row.path);
  return ctx => observe(ctx,row.path,spec);
}

function groups(name,big) {
  const kind = big ? "big" : "numeric";
  const list = entries => big ? entries.map(v => BigInt(v)) : entries;
  switch (name) {
  case "return-same-instance":
    return [[kind,[list([2,1])]]];
  case "comparefn-is-undefined":
    return [[kind,[list([42,44,46,43,45])]]];
  case "sorted-values-nan":
    return [["floats",[[2,NaN,NaN,0,1],[3,NaN,NaN,Infinity,0,-Infinity,2]]]];
  case "sorted-values": {
    const out = [[kind,[[4,3,2,1],[3,4,1,2],[3,4,3,1,0,1,2]].map(list)]];
    const signed = [list([-4,3,4,-3,2,-2,1,0])];
    if (big) return [...out,["direct",signed]];
    return [...out,["floats",[[1,0,-0,2]]],["ints",[[1,0,-0,2]]],["signed",signed],
      ["floats",[[0.5,0,1.5,1],[0.5,0,1.5,-0.5,-1,-1.5,1],[3,4,Infinity,-Infinity,1,2]]]];
  }
  default: assert.fail(name);
  }
}

// An independent stable reference. No native sort or typed-array conversion.
function lower(x,y) {
  if (Number.isNaN(x)) return false;
  if (Number.isNaN(y)) return true;
  return x < y || (Object.is(x,-0) && Object.is(y,0));
}

function ordered(xs) {
  const next = [];
  for (const x of xs) {
    let i = 0;
    while (i < next.length && !lower(x,next[i])) i++;
    next.splice(i,0,x);
  }
  return next;
}

function visits(ctx,path,all,which,list) {
  if (which === "big" || which === "numeric") {
    assert.equal(list,null,path);
    return all;
  }
  const floats = [ctx.Float64Array,ctx.Float32Array,...(ctx.Float16Array?[ctx.Float16Array]:[])];
  const ints = [ctx.Int32Array,ctx.Int16Array,ctx.Int8Array,ctx.Uint32Array,ctx.Uint16Array,
    ctx.Uint8Array,ctx.Uint8ClampedArray];
  const ctors = which === "signed" ? [...floats,ctx.Int8Array,ctx.Int16Array,ctx.Int32Array] :
    which === "floats" ? floats : ints;
  if (which !== "signed") assert.equal(list,ctx[which === "floats"?"floatArrayConstructors":"intArrayConstructors"],path);
  assert.deepEqual(Array.from(list),ctors,path);
  const factories = [...new Set(all.map(row => row.name))];
  return factories.flatMap(name => ctors.map(ctor => ({ctor,name})));
}

// Installed in a separate observed realm after the untouched run.
function observe(ctx,path,{name,big}) {
  const roster = factoryRoster(ctx,big,false,true);
  const helper = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const batches = groups(name,big);
  const explicit = name === "comparefn-is-undefined";
  const tie = name === "return-same-instance";
  const twice = explicit || tie;
  const seen = new Set();
  let next = 0, active;
  const proto = ctx.TypedArray.prototype;
  proto.sort = new Proxy(proto.sort,{
    apply(fn,self,args) {
      const direct = !active;
      let C, raw, second = false, integer = false;
      if (direct) {
        const [kind,rows] = batches[next++];
        assert.equal(kind,"direct",path);
        C = ctx.BigInt64Array;
        raw = rows[0];
      } else {
        C = active.C;
        second = twice && active.calls === 1;
        integer = active.kind === "ints";
        raw = active.rows[twice ? 0 : active.calls];
        active.calls++;
        assert.equal(active.made,twice ? 1 : active.calls,path);
      }
      const initial = raw.map(x => integer && Object.is(x,-0) ? 0 : x);
      const expected = ordered(initial);
      const before = second ? expected : initial;
      if (second) assert.equal(self,active.self,path);
      else {
        assert.ok(!seen.has(self),path);
        seen.add(self);
        if (!direct) active.self = self;
      }
      assert.equal(Object.getPrototypeOf(self),C.prototype,path);
      assert.deepEqual(Array.from(self),before,path);
      const backing = self.buffer;
      const offset = self.byteOffset;
      if (tie && second) {
        assert.equal(args.length,1,path);
        assert.equal(typeof args[0],"function",path);
        args[0] = new Proxy(args[0],{
          apply(cmp,receiver,pair) {
            assert.equal(receiver,undefined,path);
            assert.equal(pair.length,2,path);
            assert.ok(pair.every(v => before.includes(v)),path);
            const result = Reflect.apply(cmp,receiver,pair);
            assert.equal(result,0,path);
            return result;
          }
        });
      } else assert.deepEqual(Array.from(args),explicit && !second ? [undefined] : [],path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,self,path);
      assert.equal(result.buffer,backing,path);
      assert.equal(result.byteOffset,offset,path);
      assert.deepEqual(Array.from(result),expected,path);
      return result;
    }
  });
  ctx[helper] = new Proxy(ctx[helper],{
    apply(fn,self,args) {
      const [kind,rows] = batches[next++];
      assert.notEqual(kind,"direct",path);
      assert.equal(args.length,4,path);
      assert.equal(args[2],null,path);
      assert.deepEqual(Array.from(args[3]),["immutable"],path);
      const expected = visits(ctx,path,roster,kind,args[1]);
      let cursor = 0;
      args[0] = new Proxy(args[0],{
        apply(body,that,pair) {
          const row = expected[cursor++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],row.ctor,path);
          assert.equal(pair[1].name,row.name,path);
          active = {C:row.ctor,kind,rows,made:0,calls:0};
          const factory = new Proxy(pair[1],{
            apply(make,receiver,input) {
              assert.equal(input.length,1,path);
              assert.ok(Array.isArray(input[0]),path);
              assert.equal(active.made,active.calls,path);
              assert.deepEqual(Array.from(input[0]),rows[active.made++],path);
              return Reflect.apply(make,receiver,input);
            }
          });
          const result = Reflect.apply(body,that,[pair[0],factory]);
          assert.equal(active.made,rows.length,path);
          assert.equal(active.calls,twice ? 2 : rows.length,path);
          active = undefined;
          return result;
        }
      });
      const result = Reflect.apply(fn,self,args);
      assert.equal(cursor,expected.length,path);
      return result;
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(next,batches.length,path);
  };
}
