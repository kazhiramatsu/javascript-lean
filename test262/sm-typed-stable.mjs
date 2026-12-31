import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { sha256 } from "./inventory.mjs";
import { typedSlots } from "./sm-typed-set.mjs";

const cases = new Map([
  ["test/staging/sm/TypedArray/sort_stable.js",{"sha256":"e534a877f441f5d4eb472d8da6d0bb1f53a5ecdb95b07be86eeb34f8fa25bcb2","kind":"stable","probes":27,"profile":"smTypedStable","calls":9}],
]);

const helpers = new Map([
  ["assert.js", "206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js", "1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
]);

export const smTypedStablePaths = [...cases.keys()];
export function smTypedStableProfile(path) {
  return cases.get(path)?.profile;
}
export function validateSmTypedStable(row, profile) {
  const { path } = row;
  assert.equal(profile, "smTypedStable", path);
  assert.equal(smTypedStableProfile(path), profile, path);
  assert.equal(row.sha256, cases.get(path).sha256, path);
  assert.deepEqual([row.phase, row.type, row.modes, row.flags, row.features, row.includes, row.harness],
    ["positive", null, ["sloppy", "strict"], [], [], [], [...helpers.keys()]], path);
}

const timeout = 1000;
const targets = [4,8,16,32,64,128,256,512,1024];

function create(row,harness) {
  const ctx = scriptContext({ codeGeneration: { strings: false, wasm: false } });
  for (const name of row.harness) new Script(harness.get(name), {filename:name}).runInContext(ctx, {timeout});
  return ctx;
}


function powers(ctx,path) {
  const measured = new Script("Array.from({length:9}, (_,i) => 2 ** (i+2))")
    .runInContext(ctx,{timeout});
  assert.deepEqual([...measured],targets,path);
}

function monitor(ctx,path) {
  const ctor = ctx.Int8Array;
  const {proto,original,state} = typedSlots(ctx,path,ctor);
  const views = new Set();
  const buffers = new Set();
  const callbacks = new Set();
  let checked = 0;
  let active;
  const contents = ({view,buffer,n}) => {
    state(view,buffer,n,false);
    for (let j=0;j<n;j++) assert.equal(view[j],j < 3 ? 2-j : 4,path);
  };
  ctx.Int8Array = new Proxy(ctor,{
    construct(fn,args,target) {
      assert.equal(target,ctx.Int8Array,path);
      assert.equal(active,undefined,path);
      assert.equal(checked,3 * views.size,path);
      assert.ok(views.size < targets.length,path);
      const n = targets[views.size];
      assert.deepEqual([...args],[n],path);
      const view = Reflect.construct(fn,args,target);
      const buffer = original(view);
      state(view,buffer,n,false);
      assert.equal(views.has(view),false,path);
      assert.equal(buffers.has(buffer),false,path);
      views.add(view);
      buffers.add(buffer);
      active = {view,buffer,n,returned:false};
      return view;
    },
  });
  proto.sort = new Proxy(proto.sort,{
    apply(fn,self,args) {
      assert.equal(self,active.view,path);
      assert.equal(active.returned,false,path);
      contents(active);
      assert.equal(args.length,1,path);
      const [cmp] = args;
      assert.equal(typeof cmp,"function",path);
      assert.equal(callbacks.has(cmp),false,path);
      callbacks.add(cmp);
      const observed = new Proxy(cmp,{
        apply(compare,receiver,pair) {
          assert.equal(receiver,undefined,path);
          assert.equal(pair.length,2,path);
          const [a,b] = pair;
          for (const x of pair) assert.ok([0,1,2,4].includes(x),path);
          const result = Reflect.apply(compare,receiver,pair);
          assert.equal(result,Math.floor(a/4)-Math.floor(b/4),path);
          return result;
        },
      });
      const out = Reflect.apply(fn,self,[observed]);
      assert.equal(out,self,path);
      contents(active);
      active.returned = true;
      return out;
    },
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      assert.ok(active?.returned,path);
      const index = checked % 3;
      assert.equal(self,ctx.assert,path);
      assert.deepEqual([...args],[active.view[index],2-index],path);
      const out = Reflect.apply(fn,self,args);
      assert.equal(out,undefined,path);
      checked++;
      if (index === 2) active = undefined;
      return out;
    },
  });
  return () => {
    assert.equal(active,undefined,path);
    assert.equal(checked,cases.get(path).probes,path);
    assert.equal(callbacks.size,targets.length,path);
    assert.equal(views.size,targets.length,path);
    assert.equal(buffers.size,targets.length,path);
  };
}

export function observeSmTypedStable({row,source,profile},harness) {
  validateSmTypedStable(row,profile);
  const { path } = row;
  assert.equal(sha256(source), row.sha256, path);
  for (const [name,digest] of helpers) assert.equal(sha256(harness.get(name)),digest,name);
  for (const mode of row.modes) {
    const script = new Script((mode === "strict" ? '"use strict";\n' : "") + source, { filename:path });
    const fresh = create(row,harness);
    assert.equal(script.runInContext(fresh,{timeout}), undefined, path);
    powers(fresh,path);
    const ctx = create(row,harness);
    powers(ctx,path);
    const finish = monitor(ctx,path);
    assert.equal(script.runInContext(ctx,{timeout}), undefined, path);
    finish();
  }
  return row.modes.length;
}
