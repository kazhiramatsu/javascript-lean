import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
]);

const directory = /^test\/built-ins\/TypedArray\/prototype\/at\/(index-argument-tointeger|index-non-numeric-argument-tointeger(-invalid)?|return-abrupt-from-this|returns-item(-relative-index)?|returns-undefined-for-(holes-in-sparse-arrays|out-of-range-index))\.js$/;

export const typedRelativeProfile = path => directory.test(path) ? "typedRelative" : undefined;

export function typedRelativeMetadata(row,profile) {
  assert.ok(profile === "typedRelative" && directory.test(row.path),row.path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],["TypedArray","TypedArray.prototype.at"],
      ["testTypedArray.js"],Array.from(helpers.keys())],row.path);
}

export function typedRelativePlan(row,source,harness,profile) {
  typedRelativeMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),helpers.get(name),name);
  return ctx => observe(ctx,row.path,directory.exec(row.path)[1]);
}

const hook = Symbol(), invalid = Symbol(), literal = Symbol(), empty = Symbol();
function plan(stem) {
  const initial = [0,1,2,3];
  switch (stem) {
    case "index-argument-tointeger": return [initial,[hook]];
    case "index-non-numeric-argument-tointeger-invalid": return [initial,[invalid]];
    case "index-non-numeric-argument-tointeger": return [initial,[false,null,undefined,"",literal,empty,true,"1"]];
    case "return-abrupt-from-this": return [null,[undefined,null]];
    case "returns-item-relative-index": return [[1,2,3,4,5],[0,-1,-2,-3,-4]];
    case "returns-item": return [[1,2,3,4],[0,1,2,3]];
    case "returns-undefined-for-holes-in-sparse-arrays":
      return [[0,1,,3,4,,6],[0,1,2,3,4,5,6,-0,-1,-2,-3,-4,-5,-6]];
    case "returns-undefined-for-out-of-range-index": return [[],[-2,0,1]];
    default: assert.fail(stem);
  }
}

function observe(ctx,path,stem) {
  const [raw,requests] = plan(stem);
  const borrowed = raw === null;
  const roster = factoryRoster(ctx,false,borrowed);
  const current = ctx.TypedArray.prototype;
  const fresh = new Set();
  let calls = 0, cursor = 0, early = 0, active;
  current.at = new Proxy(current.at,{
    apply(fn,self,args) {
      if (borrowed) {
        const i = active ? active.calls++ : early++;
        assert.ok(i < requests.length,path);
        assert.equal(self,requests[i],path);
        assert.equal(args.length,0,path);
        return mustThrow(ctx,path,() => Reflect.apply(fn,self,args));
      }
      assert.ok(active?.made,path);
      assert.ok(active.calls < requests.length,path);
      assert.equal(args.length,1,path);
      if (active.calls === 0) {
        assert.equal(Object.getPrototypeOf(self),active.ctor.prototype,path);
        assert.ok(!fresh.has(self),path);
        fresh.add(self);
        active.receiver = self;
      }
      assert.equal(self,active.receiver,path);
      assert.deepEqual(Array.from(self),active.cells,path);
      const request = requests[active.calls++];
      const arg = args[0];
      let n, count = 0;
      if (request === invalid) {
        assert.equal(typeof arg,"symbol",path);
        return mustThrow(ctx,path,() => Reflect.apply(fn,self,args));
      } else if (request === hook) {
        arg.valueOf = new Proxy(arg.valueOf,{
          apply(method,receiver,argv) {
            ++count;
            assert.equal(receiver,arg,path);
            assert.equal(argv.length,0,path);
            const result = Reflect.apply(method,receiver,argv);
            assert.equal(result,1,path);
            return result;
          }
        });
        n = 1;
      } else if (request === literal) {
        assert.equal(typeof arg,"function",path);
        n = 0;
      } else if (request === empty) {
        assert.ok(Array.isArray(arg) && arg.length === 0,path);
        n = 0;
      } else {
        assert.equal(arg,request,path);
        n = request === "1" || request === true ? 1 : typeof request === "number" ? request : 0;
      }
      const k = n < 0 ? raw.length+n : n;
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,active.cells[k],path);
      assert.equal(count,request === hook ? 1 : 0,path);
      return result;
    }
  });
  ctx.testWithTypedArrayConstructors = new Proxy(ctx.testWithTypedArrayConstructors,{
    apply(fn,self,args) {
      assert.equal(++calls,1,path);
      assert.equal(early,borrowed ? 2 : 0,path);
      assert.equal(args.length,borrowed ? 3 : 1,path);
      if (borrowed) {
        assert.equal(args[1],null,path);
        assert.deepEqual(Array.from(args[2]),["passthrough"],path);
      }
      args[0] = new Proxy(args[0],{
        apply(body,that,pair) {
          const row = roster[cursor++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],row.ctor,path);
          assert.equal(pair[1].name,row.name,path);
          const hole = row.ctor.name.startsWith("Float") ? NaN : 0;
          active = {calls:0,made:false,ctor:row.ctor,cells:raw && Array.from(raw,x => x ?? hole)};
          const factory = new Proxy(pair[1],{
            apply(make,receiver,input) {
              assert.ok(!borrowed && !active.made,path);
              assert.equal(input.length,1,path);
              const a = input[0];
              assert.ok(Array.isArray(a),path);
              assert.deepEqual(Reflect.ownKeys(a),Reflect.ownKeys(raw),path);
              assert.deepEqual(Array.from(a),Array.from(raw),path);
              active.made = true;
              return Reflect.apply(make,receiver,input);
            }
          });
          const result = Reflect.apply(body,that,[pair[0],factory]);
          assert.equal(active.calls,requests.length,path);
          assert.equal(active.made,!borrowed,path);
          if (!borrowed) assert.deepEqual(Array.from(active.receiver),active.cells,path);
          active = undefined;
          return result;
        }
      });
      return Reflect.apply(fn,self,args);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.deepEqual([calls,cursor,early],[1,roster.length,borrowed ? 2 : 0],path);
  };
}

function mustThrow(ctx,path,run) {
  try {
    run();
  } catch (error) {
    assert.equal(Object.getPrototypeOf(error),ctx.TypeError.prototype,path);
    throw error;
  }
  assert.fail(path);
}
