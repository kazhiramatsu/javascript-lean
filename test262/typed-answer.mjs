import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
]);

const directory = /^test\/built-ins\/TypedArray\/prototype\/(find(?:Last)?(?:Index)?|forEach|reduce(?:Right)?)\/(BigInt\/)?([a-z-]+)\.js$/;
const findSuccess = "return-found-value-predicate-result-is-true";
const findFailure = "return-undefined-if-predicate-returns-false-value";
const indexSuccess = "return-index-predicate-result-is-true";
const indexFailure = "return-negative-one-if-predicate-returns-false-value";

function script(path) {
  const parts = directory.exec(path);
  if (!parts) return;
  const [,method,family,name] = parts;
  const big = !!family;
  const indexed = method.endsWith("Index");
  const backward = method.includes("Last") || method.endsWith("Right");
  const fold = method.startsWith("reduce");
  const hit = name === (indexed ? indexSuccess : findSuccess);
  const lookup = method.startsWith("find");
  if (lookup ? !(hit || name === (indexed ? indexFailure : findFailure)) :
      fold ? name !== "result-is-last-callbackfn-return" : name !== "returns-undefined") return;
  const features = [...(big?["BigInt"]:[]),...(lookup && (hit || !indexed)?["Symbol"]:[]),
    "TypedArray",...(method.includes("Last")?["array-find-from-last"]:[])];
  return {method,big,indexed,backward,fold,hit,features};
}

export function typedAnswerProfile(path) {
  return script(path) && "typedAnswer";
}

export function typedAnswerMetadata(row,profile) {
  const spec = script(row.path);
  assert.ok(spec && profile === typedAnswerProfile(row.path),row.path);
  const includes = ["testTypedArray.js"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],spec.features,includes,["assert.js","sta.js",...includes]],row.path);
}

export function typedAnswerPlan(row,source,harness,profile) {
  typedAnswerMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),helpers.get(name),name);
  const spec = script(row.path);
  return ctx => observe(ctx,row.path,spec,arrange(spec));
}

const freshObject = Symbol(), freshSymbol = Symbol();

function arrange({method,big,indexed,backward,fold,hit}) {
  const convert = xs => big ? xs.map(x => BigInt(x)) : xs;
  if (fold) {
    const source = convert([1,2,3]);
    return [
      {source,steps:[{count:2,reply:i => i === 1 ? 42 : undefined,expected:42}]},
      {source,steps:[{count:3,reply:i => i === 2 ? 7 : undefined,expected:7,seed:0}]},
    ];
  }
  if (method === "forEach") return [
    {source:42,steps:[{count:42,reply:() => 42,expected:undefined}]},
    {source:1,steps:[{count:1,reply:() => null,expected:undefined}]},
  ];
  if (!hit) {
    const source = indexed ? convert([1,2,3]) : 3;
    const steps = [false,"",undefined,null,0,-0,NaN].map(value =>
      ({count:3,reply:() => value,expected:indexed ? -1 : undefined}));
    return [{source,steps}];
  }
  const source = convert(indexed ? [39,3,9] : [39,2,62]);
  const first = backward ? 2 : 0, last = 2-first;
  const expected = indexed ? first : source[first];
  const steps = [
    {count:1,reply:() => true,expected},
    {count:3,reply:i => i === 2,expected:indexed ? last : source[last]},
    ...["string",freshObject,freshSymbol,1,-1].map(value => ({count:1,reply:() => value,expected})),
  ];
  return [{source,steps}];
}

function observe(ctx,path,{method,big,backward,fold},runs) {
  const roster = factoryRoster(ctx,big);
  const proto = ctx.TypedArray.prototype;
  const name = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const seen = new Set();
  let calls = 0, cursor = 0, active;
  function check(actual,wanted) {
    if (wanted === freshSymbol || wanted === freshObject) {
      assert.ok(!seen.has(actual),path);
      seen.add(actual);
      if (wanted === freshSymbol) {
        assert.equal(typeof actual,"symbol",path);
        assert.equal(actual.description,"",path);
      } else {
        assert.equal(Object.getPrototypeOf(actual),ctx.Object.prototype,path);
        assert.deepEqual(Reflect.ownKeys(actual),[],path);
      }
    } else assert.equal(actual,wanted,path);
  }
  proto[method] = new Proxy(proto[method],{
    apply(fn,self,args) {
      const {source,steps} = runs[active.created-1];
      const before = Array.isArray(source) ? source : Array(source).fill(big ? 0n : 0);
      const step = steps[active.position++];
      assert.equal(Object.getPrototypeOf(self),active.ctor.prototype,path);
      assert.deepEqual(Array.from(self),before,path);
      if (active.position === 1) {
        assert.ok(!seen.has(self),path);
        seen.add(self);
        active.self = self;
      } else assert.equal(active.self,self,path);
      const seeded = Object.hasOwn(step,"seed");
      assert.equal(args.length,seeded ? 2 : 1,path);
      if (seeded) assert.equal(args[1],step.seed,path);
      let count = 0;
      let accumulator = seeded ? step.seed : before[backward ? before.length-1 : 0];
      args[0] = new Proxy(args[0],{
        apply(cb,that,input) {
          assert.equal(that,undefined,path);
          const pos = count + (fold && !seeded ? 1 : 0);
          const index = backward ? before.length-1-pos : pos;
          assert.ok(index >= 0 && index < before.length,path);
          assert.equal(input.length,fold ? 4 : 3,path);
          if (fold) assert.equal(input[0],accumulator,path);
          assert.equal(input.at(-3),before[index],path);
          assert.equal(input.at(-2),index,path);
          assert.equal(input.at(-1),self,path);
          accumulator = Reflect.apply(cb,that,input);
          check(accumulator,step.reply(count++));
          return accumulator;
        }
      });
      const answer = Reflect.apply(fn,self,args);
      assert.equal(count,step.count,path);
      check(answer,step.expected);
      assert.deepEqual(Array.from(self),before,path);
      return answer;
    }
  });
  ctx[name] = new Proxy(ctx[name],{
    apply(fn,self,args) {
      assert.equal(++calls,1,path);
      assert.equal(args.length,1,path);
      args[0] = new Proxy(args[0],{
        apply(body,that,pair) {
          const row = roster[cursor++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],row.ctor,path);
          assert.equal(pair[1].name,row.name,path);
          active = {ctor:row.ctor,created:0,position:0};
          const factory = new Proxy(pair[1],{
            apply(make,receiver,input) {
              assert.equal(input.length,1,path);
              if (active.created) assert.equal(active.position,runs[active.created-1].steps.length,path);
              const {source} = runs[active.created++];
              if (Array.isArray(source)) {
                assert.ok(Array.isArray(input[0]),path);
                assert.deepEqual(Array.from(input[0]),source,path);
              } else assert.equal(input[0],source,path);
              active.position = 0;
              return Reflect.apply(make,receiver,input);
            }
          });
          const result = Reflect.apply(body,that,[pair[0],factory]);
          assert.equal(active.created,runs.length,path);
          assert.equal(active.position,runs.at(-1).steps.length,path);
          active = undefined;
          return result;
        }
      });
      return Reflect.apply(fn,self,args);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.deepEqual([calls,cursor],[1,roster.length],path);
  };
}
