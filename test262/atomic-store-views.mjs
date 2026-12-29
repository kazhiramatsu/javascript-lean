import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, scripts } from "./function-checked.mjs";

import { monitorViews } from "./atomic-views.mjs";

const cases = new Map([
  ["test/built-ins/Atomics/store/bigint/good-views.js",{"sha256":"014e658320e762d91e97cb5025c44d391d58cc8ba0f31ddc1f55033803d80085","profile":"atomicStoreViews","kind":"store","probes":46}],
  ["test/built-ins/Atomics/store/good-views.js",{"sha256":"e0c7de04683c9f4f1ca6c7337004d0808741cc7c6ab518ac58d1c155dc04cec3","profile":"atomicStoreViews","kind":"store","probes":162}],
]);
const profiles = new Map([["atomicStoreViews",{
  flags:[],modes:["sloppy","strict"],includes:["testAtomics.js","testTypedArray.js"]
}]]);
const helpers = new Map([...scripts,
  ["testAtomics.js","b8a4586e68cd3af01d1297c1ed19f82c59438c731bf847b3325f81ca4b801f33"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"]
]);
const guard = pinned(cases,profiles,helpers);
export const { permitsEval, verifyEval } = guard;

function watch(obj,name,trap) {
  obj[name] = new Proxy(obj[name],{apply:trap});
}

// The value is read in the store, then in its expected-result argument,
// then as the control assignment's right-hand side. Keep the original
// object live and check the writes visible to each method invocation.
function storeHooks(ctx,path,big,lane) {
  const expected = big ? [10n,-5n,12345n,123456789n,33n,33n]
    : [10,-5,12345,123456789,3,33,33,0];
  const objSlot = big ? 5 : 6;
  const inputs = big ? [10n,-5n,12345n,123456789n,33n,null]
    : [10,-5,12345,123456789,Math.PI,"33",null,undefined];
  const events=[];
  let active=-1, value, before, calls=0, initial=0, waiting=false;
  // Replacing BigInt for one constructor would persist during the
  // next callback. Restore all monitored builtins before unwinding.
  const restore=[];
  function follow(obj,name,hook) {
    const intrinsic=obj[name];
    watch(obj,name,(fn,self,args) => {
      const out=Reflect.apply(fn,self,args);
      assert.equal(args.length,1,path);
      hook(args[0],out);
      return out;
    });
    restore.push(() => { obj[name]=intrinsic; });
  }
  if (big) {
    follow(ctx,"BigInt",(arg,out) => {
      if (active<0) {
        assert.equal(++initial,1,path);
        assert.equal(arg,"33",path);
        assert.equal(out,33n,path);
      } else {
        assert.equal(waiting,true,path);
        assert.equal(arg,value,path);
        assert.equal(out,expected[active],path);
        events.push("BigInt");
      }
    });
  } else {
    assert.equal(ctx.Math.PI,Math.PI,path);
    for (const key of ["isNaN","isFinite","abs","floor"]) {
      follow(key==="abs" || key==="floor" ? ctx.Math : ctx,key,(arg,out) => {
        assert.equal(waiting,true,path);
        const v=active===objSlot ? 33 : Number(inputs[active]);
        assert.equal(arg,key==="floor" ? Math.abs(v) : v,path);
        const answer=key==="isNaN" ? Number.isNaN(v) :
          key==="isFinite" ? Number.isFinite(v) : key==="abs" ? Math.abs(v) : Math.floor(Math.abs(v));
        assert.equal(out,answer,path);
        events.push(key);
      });
    }
  }
  return {
    before(arg,ordinal) {
      assert.equal(ordinal,++active+1,path);
      assert.equal(waiting,false,path);
      assert.equal(initial,big ? 1 : 0,path);
      value=arg;
      before=lane.control[0];
      if (active!==objSlot) {
        assert.equal(arg,inputs[active],path);
      } else {
        assert.equal(Object.getPrototypeOf(arg),ctx.Object.prototype,path);
        assert.deepEqual(Reflect.ownKeys(arg),["valueOf"],path);
        watch(arg,"valueOf",(fn,self,args) => {
          assert.equal(active,objSlot,path);
          assert.equal(self,arg,path);
          assert.equal(args.length,0,path);
          assert.equal(lane.control[0],before,path);
          if (calls>0) assert.equal(lane.view[3],lane.narrow(expected[active]),path);
          const out=Reflect.apply(fn,self,args);
          assert.equal(out,expected[active],path);
          calls++;
          return out;
        });
      }
      return expected[active];
    },
    returned() {
      if (active===objSlot) assert.equal(calls,1,path);
      assert.equal(lane.control[0],before,path);
      assert.equal(lane.view[3],lane.narrow(expected[active]),path);
      waiting=true;
    },
    probe(ordinal) {
      const first=ordinal%2===1;
      assert.equal(ordinal,2*active+(first ? 1 : 2),path);
      assert.equal(waiting,first,path);
      const stored=lane.narrow(expected[active]);
      assert.equal(lane.view[3],stored,path);
      assert.equal(lane.control[0],first ? before : stored,path);
      if (active===objSlot) assert.equal(calls,first ? 2 : 3,path);
      const methods=big ? ["BigInt"] : value===undefined ? ["isNaN"] :
        expected[active]<0 ? ["isNaN","isFinite","abs","floor"] : ["isNaN","isFinite","floor"];
      assert.deepEqual(events.splice(0),first ? methods : [],path);
      waiting=false;
    },
    finish() {
      assert.equal(active+1,inputs.length,path);
      assert.equal(calls,3,path);
      assert.equal(waiting,false,path);
      assert.equal(events.length,0,path);
      for (const undo of restore) undo();
    }
  };
}

export const atomicStoreViews = makeObserver(cases,(ctx,row,mode,spec,source) =>
  monitorViews(ctx,row,mode,spec,source,guard,storeHooks));
