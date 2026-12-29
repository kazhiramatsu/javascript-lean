import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
  ["detachArrayBuffer.js","d487a9c3c7d51b7e9d66c5fce89929ab3d09a6341d21a833e38f9caba6bf2e0e"],
]);

const directory = /^test\/built-ins\/TypedArrayConstructors\/internals\/(GetOwnProperty|HasProperty)\/(BigInt\/)?(enumerate-detached-buffer|infinity-with-detached-buffer)\.js$/;

function scenario(path) {
  const [,area,family,stem] = directory.exec(path) ?? [];
  if (!area) return;
  const scope = area === "HasProperty";
  if (scope !== stem.startsWith("infinity")) return;
  return {path,scope,big:!!family,profile:scope ? "typedOwnInfinity" : "typedOwnDetach"};
}

export const typedOwnDetachProfile = path => scenario(path)?.profile;

export function typedOwnDetachMetadata(row,profile) {
  const info = scenario(row.path);
  assert.ok(info && info.profile === profile,row.path);
  const features = ["align-detached-buffer-semantics-with-web-reality",
    ...(info.big ? ["BigInt"] : []),"TypedArray"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,info.scope ? ["noStrict"] : [],info.scope ? ["sloppy"] : ["sloppy","strict"],
     features,["testTypedArray.js","detachArrayBuffer.js"],Array.from(helpers.keys())],row.path);
}

export function typedOwnDetachPlan(row,source,harness,profile) {
  typedOwnDetachMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),helpers.get(name),name);
  return (ctx,mode) => {
    assert.ok(row.modes.includes(mode),row.path);
    return observe(ctx,scenario(row.path));
  };
}

function observe(ctx,{path,scope,big}) {
  const name = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const roster = factoryRoster(ctx,big,true);
  let calls = 0, cursor = 0, active, detaches = 0;
  const fresh = new Set();
  const initial = scope ? 1 : 42;
  const value = big ? 9n : 9;
  function monitor(ctor) {
    return new Proxy(ctor,{
      construct(fn,args) {
        const a = active;
        assert.equal(a.phase,"new",path);
        assert.equal(args.length,1,path);
        if (scope) {
          assert.ok(Array.isArray(args[0]),path);
          assert.equal(args[0].length,1,path);
          const n = args[0][0];
          assert.deepEqual(Reflect.ownKeys(n),["valueOf"],path);
          n.valueOf = new Proxy(n.valueOf,{
            apply(convert,self,argv) {
              assert.equal(a.phase,"new",path);
              assert.equal(self,n,path);
              assert.equal(argv.length,0,path);
              const answer = Reflect.apply(convert,self,argv);
              assert.equal(answer,value,path);
              a.phase = "converted";
              return answer;
            }
          });
        } else assert.equal(args[0],initial,path);
        const view = Reflect.construct(fn,args,fn);
        assert.equal(a.phase,scope ? "converted" : "new",path);
        assert.equal(Object.getPrototypeOf(view),ctor.prototype,path);
        assert.equal(view.length,initial,path);
        assert.equal(view.byteOffset,0,path);
        if (scope) assert.equal(view[0],value,path);
        assert.ok(!fresh.has(view) && !fresh.has(view.buffer),path);
        fresh.add(view);
        fresh.add(view.buffer);
        a.view = view;
        a.phase = scope ? "written" : "detach";
        return view;
      }
    });
  }
  ctx.$DETACHBUFFER = new Proxy(ctx.$DETACHBUFFER,{
    apply(fn,self,args) {
      const a = active;
      assert.equal(a.phase,"detach",path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],a.view.buffer,path);
      assert.equal(args[0].detached,false,path);
      assert.equal(Reflect.ownKeys(a.view).length,initial,path);
      const out = Reflect.apply(fn,self,args);
      assert.equal(out,undefined,path);
      detaches++;
      assert.equal(args[0].detached,true,path);
      assert.equal(a.view.buffer,args[0],path);
      assert.equal(a.view.length,0,path);
      assert.deepEqual(Reflect.ownKeys(a.view),[],path);
      if (scope) {
        for (const k of ["Infinity","counter","assert"]) assert.equal(Reflect.has(a.view,k),false,path);
      } else {
        for (const k in a.view) assert.fail(path+" unexpected key "+k);
      }
      a.phase = "final";
      return out;
    }
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      const a = active;
      assert.ok(["initial","written","final"].includes(a.phase),path);
      const n = !scope || a.phase === "initial" ? 0 : 1;
      assert.deepEqual(Array.from(args).slice(0,2),[n,n],path);
      a.phase = a.phase === "initial" ? "new" : a.phase === "written" ? "detach" : "done";
      return Reflect.apply(fn,self,args);
    }
  });
  ctx[name] = new Proxy(ctx[name],{
    apply(fn,self,args) {
      assert.equal(calls++,0,path);
      assert.equal(args.length,3,path);
      assert.equal(args[1],null,path);
      assert.deepEqual(Array.from(args[2]),["passthrough"],path);
      args[0] = new Proxy(args[0],{
        apply(body,receiver,pair) {
          const row = roster[cursor++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],row.ctor,path);
          assert.equal(pair[1].name,row.name,path);
          active = {phase:scope ? "initial" : "new"};
          const result = Reflect.apply(body,receiver,[monitor(row.ctor),pair[1]]);
          assert.equal(active.phase,"done",path);
          assert.equal(result,undefined,path);
          active = undefined;
          return result;
        }
      });
      return Reflect.apply(fn,self,args);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.deepEqual([calls,cursor,detaches],[1,roster.length,roster.length],path);
    return detaches;
  };
}
