import assert from "node:assert/strict";
import { Script } from "node:vm";
import { pinned, scripts } from "./function-checked.mjs";
import { factoryHost } from "./realm.mjs";
import { makeObserver, sameChecks } from "./try-flow.mjs";
import { shell } from "./sm-typed-shell.mjs";
import { typedSlots } from "./sm-typed-set.mjs";

const helper = "sm/non262-TypedArray-shell.js";
const harness = new Map([...scripts, [helper, "3798d277ac8f105b65ad26602b500b497af7f3361fd14a169c58a601c605bb2e"]]);
const allowed = new Map([
  ["test/staging/sm/TypedArray/constructor-typedarray-species-other-global.js",["16c99065d9b7b59111635bbcad0363e037d0c165cd72cc885b1b4ca09e801686","smTypedForeign",2]],
  ["test/staging/sm/TypedArray/constructor-ArrayBuffer-species-wrap.js",["1488ba65698815538bd61ba195ff0bca6c659e2569be23b91a6d83e1db7242d0","smTypedWrap",221]],
  ["test/staging/sm/TypedArray/Tconstructor-fromTypedArray-byteLength.js",["68177aed611133d1efff2ccc24d19f24fbe96310837193a30ca10eb2c179a054","smTypedAcross",400]],
]);

// Each profile authenticates its single source separately. forOfPlan must
// call verifyEval before creating the caller with strings disabled. Its
// true result applies only to the fresh foreign context.
export function foreignGate(cases,profile) {
  const gate = pinned(cases, new Map([
    [profile,{flags:[],modes:["sloppy","strict"],includes:[helper]}],
  ]),harness);

  function verifyEval(row,which,helpers) {
    if (profile !== which) return false;
    const spec = cases.get(row.path);
    assert.ok(spec,row.path);
    assert.deepEqual(allowed.get(row.path),[spec.sha256,profile,spec.evals],row.path);
    assert.deepEqual(row.features,[],row.path);
    assert.equal(gate.verifyEval(row,profile,helpers),true,row.path);
    return true;
  }

  function install(ctx,row,spec,source,setup) {
    const { path } = row;
    gate.requireSource(row,spec,source);
    assert.ok(gate.permitsEval(row,profile),path);
    assert.deepEqual(allowed.get(path),[spec.sha256,profile,spec.evals],path);
    assert.ok(!("$262" in ctx),path);
    const local = ctx.eval;
    let peer, active, count = 0, returns = 0;
    const check = factoryHost(ctx,1,global => {
      assert.equal(peer,undefined,path);
      peer = global;
      for (const key of ["eval","Object","Array","ArrayBuffer","SharedArrayBuffer","Int32Array","Error"]) {
        assert.equal(typeof global[key],"function",path);
        assert.notEqual(global[key],ctx[key],path);
      }
      for (const key of ["$262","assert","typedArrayConstructors"]) {
        assert.ok(!(key in peer),path);
      }
      const plan = setup(global);
      active = new Proxy(global.eval,{
        apply(fn,self,args) {
          assert.equal(self,global,path);
          assert.equal(args.length,1,path);
          assert.equal(typeof args[0],"string",path);
          assert.equal(count,returns,path);
          assert.ok(count < spec.evals,path);
          const { text, result } = plan(count++);
          assert.equal(args[0],text,path);
          const value = Reflect.apply(fn,self,args);
          result(value);
          returns++;
          return value;
        }
      });
      global.eval = active;
      assert.equal(global.eval,active,path);
    });
    return () => {
      check();
      assert.equal(peer.eval,active,path);
      assert.equal(ctx.eval,local,path);
      assert.equal(count,spec.evals,path);
      assert.equal(returns,spec.evals,path);
      return peer;
    };
  }
  return { verifyEval, install };
}

const cases = new Map([
  ["test/staging/sm/TypedArray/constructor-typedarray-species-other-global.js",{"sha256":"16c99065d9b7b59111635bbcad0363e037d0c165cd72cc885b1b4ca09e801686","kind":"foreign","probes":60,"profile":"smTypedForeign","evals":2,"dynamic":true}],
]);

const gate = foreignGate(cases,"smTypedForeign");
export const verifyEval = gate.verifyEval;

export const smTypedForeign = makeObserver(cases, (ctx,row,mode,spec,source) => {
  const { path } = row;
  const { native, prototype } = shell(ctx,path);
  const slots = [...native].map(c => typedSlots(ctx,path,c));
  const ab = ctx.ArrayBuffer;
  const expressions = ["new Int32Array(0)","new Int32Array(new SharedArrayBuffer(0))"];
  const pairs = [...native].flatMap(c => [
    [c.prototype,c.prototype],[ab.prototype,ab.prototype],[ab,ab],
  ]);
  const finish = sameChecks(ctx,path,[...pairs,...pairs]);
  assert.equal(2*pairs.length,spec.probes,path);
  const donors = [], views = new Set(), buffers = new Set();
  let installed = 0, invoked = 0, reads = 0;
  const realm = gate.install(ctx,row,spec,source,global => index => ({
    text: expressions[index],
    result(view) {
      assert.equal(donors.length,index,path);
      assert.equal(Object.getPrototypeOf(view),global.Int32Array.prototype,path);
      assert.equal(view.length,0,path);
      const buffer = slots[0].original(view);
      const brand = index === 0 ? global.ArrayBuffer : global.SharedArrayBuffer;
      assert.equal(Object.getPrototypeOf(buffer),brand.prototype,path);
      assert.equal(buffer.byteLength,0,path);
      assert.ok(!Object.hasOwn(buffer,"constructor"),path);
      donors.push({view,buffer});
    },
  }));
  const slot = slots[0].slot;
  Object.defineProperty(prototype,"buffer",{...slot,get: new Proxy(slot.get,{
    apply(fn,self,args) {
      assert.equal(args.length,0,path);
      assert.equal(donors.length,2,path);
      assert.ok(installed > 0,path);
      assert.equal(installed,1 + Math.floor(reads/(2*native.length)),path);
      const buf = Reflect.apply(fn,self,args);
      const position = Math.floor(reads/2) % native.length;
      slots[position].state(self,buf,0,false);
      if (reads % 2 === 0) {
        assert.ok(!views.has(self) && !buffers.has(buf),path);
        views.add(self);
        buffers.add(buf);
      } else {
        assert.equal(self,[...views].at(-1),path);
        assert.equal(buf,[...buffers].at(-1),path);
      }
      reads++;
      return buf;
    },
  })});
  ctx.Object.defineProperty = new Proxy(ctx.Object.defineProperty,{
    apply(fn,self,args) {
      assert.equal(self,ctx.Object,path);
      assert.equal(args.length,3,path);
      assert.equal(donors.length,2,path);
      assert.equal(reads,installed*native.length*2,path);
      const donor = donors[installed++];
      assert.equal(args[0],donor.buffer,path);
      assert.equal(args[1],"constructor",path);
      assert.deepEqual(Reflect.ownKeys(args[2]),["get"],path);
      const trap = args[2].get;
      assert.equal(Object.getPrototypeOf(trap),ctx.Function.prototype,path);
      const getter = new Proxy(trap,{
        apply(...call) {
          invoked++;
          return Reflect.apply(...call);
        },
      });
      args[2].get = getter;
      donor.getter = getter;
      const value = Reflect.apply(fn,self,args);
      assert.equal(value,donor.buffer,path);
      return value;
    },
  });
  return output => {
    assert.equal(output,undefined,path);
    const peer = realm();
    finish();
    assert.equal(installed,2,path);
    assert.equal(invoked,0,path);
    assert.equal(views.size,20,path);
    assert.equal(buffers.size,20,path);
    assert.equal(reads,40,path);
    const read = name => new Script(name).runInContext(ctx,{timeout:1000});
    assert.equal(read("otherGlobal"),peer,path);
    const arr = read("typedArrays");
    assert.equal(Object.getPrototypeOf(arr),ctx.Array.prototype,path);
    assert.equal(arr.length,2,path);
    assert.notEqual(donors[0].view,donors[1].view,path);
    assert.notEqual(donors[0].buffer,donors[1].buffer,path);
    for (const [i,{view,buffer,getter}] of donors.entries()) {
      assert.equal(view,arr[i],path);
      assert.equal(slots[0].original(view),buffer,path);
      assert.deepEqual(Object.getOwnPropertyDescriptor(buffer,"constructor"),
        {get:getter,set:undefined,enumerable:false,configurable:false},path);
      assert.throws(() => buffer.constructor,error =>
        Object.getPrototypeOf(error) === ctx.Error.prototype &&
        error.message === "constructor property accessed",path);
    }
    assert.equal(invoked,2,path);
  };
});
