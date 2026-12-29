import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
]);

const directory = /^test\/built-ins\/TypedArrayConstructors\/internals\/Set\/(BigInt\/)?key-is-(canonical-invalid-index|valid-index)-(prototype-chain-set|reflect-set)\.js$/;

function script(path) {
  const hit = directory.exec(path);
  if (hit) return {big:!!hit[1],miss:hit[2] === "canonical-invalid-index",chain:hit[3] === "prototype-chain-set"};
}

export function typedOtherSetProfile(path) {
  if (script(path)) return "typedOtherSet";
}

export function typedOtherSetMetadata(row,profile) {
  const spec = script(row.path);
  assert.ok(spec && profile === "typedOtherSet",row.path);
  const features = [...(spec.big ? ["BigInt"] : []),"TypedArray",spec.chain ? "Proxy" : "Reflect"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,["testTypedArray.js"],Array.from(helpers.keys())],row.path);
}

export function typedOtherSetPlan(row,source,harness,profile) {
  typedOtherSetMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),helpers.get(name),name);
  return ctx => observe(ctx,row.path,script(row.path));
}

// Each row has a fresh target, a distinct receiver, a source value and
// the expected Boolean. Invalid target keys never reach the receiver.
function schedule({miss,chain}) {
  const row = (key,kind,len = 1,accepted = true,other = 0) => ({key,kind,len,accepted,other});
  if (chain) {
    const groups = (miss ? [1,1.5,-1] : [0]).flatMap(key => [
      row(key,"child"),row(key,"proxy"),row(key,"closed",1,miss)
    ]);
    const key = miss ? 1 : 0;
    return [...groups,row(key,"array"),row(key,"string")];
  }
  if (!miss) return [
    row(0,"plain"),row(0,"typed",1,true,1),row(1,"typed",2,false,1),
    row(0,"closed",1,false),row(0,"accessor",1,false),row(0,"fixed",1,false)
  ];
  return [...[1,1.5,-1].flatMap(key => [
    row(key,"plain"),row(key,"typed",1,true,1),row(key,"accessor"),row(key,"fixed"),row(key,"closed")
  ]),row(1,"typed",1,true,2)];
}

function observe(ctx,path,spec) {
  const {big,miss,chain} = spec;
  const roster = factoryRoster(ctx,big,true);
  const rows = schedule(spec);
  const helper = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const zero = big ? 0n : 0, one = big ? 1n : 1;
  const prim = big ? ctx.BigInt.prototype : ctx.Number.prototype;
  const unbox = prim.valueOf;
  const scalar = big ? 2n : 2.3;
  const desc = Object.getOwnPropertyDescriptor;
  const own = Object.hasOwn;
  let group, trial, visits = 0, calls = 0;
  const result = () => {
    if (big) return 2n;
    switch (group.C.name) {
      case "Float64Array": return 2.3;
      case "Float32Array": return Math.fround(2.3);
      case "Float16Array": return 2.30078125;
      default: return 2;
    }
  };
  function relay(holder,name,wrap) {
    holder[name] = new Proxy(holder[name],{apply:wrap});
  }
  function receive(receiver) {
    assert.equal(trial.receiver,undefined,path);
    assert.notEqual(trial.target,receiver,path);
    trial.receiver = receiver;
  }
  function targetStable() {
    assert.deepEqual(Array.from(trial.target),Array(trial.len).fill(zero),path);
    assert.equal(own(trial.target,trial.key),!miss,path);
    assert.equal(ctx.valueOfCalls,0,path);
  }

  function finish() {
    if (!trial) return;
    targetStable();
    const {kind,key,receiver,accepted,other} = trial;
    assert.ok(receiver,path);
    assert.equal(trial.reflected,!chain,path);
    assert.equal(trial.caught,chain && !accepted,path);
    if (chain) assert.equal(Object.getPrototypeOf(receiver),trial.target,path);
    if (kind === "closed") assert.equal(Object.isExtensible(receiver),false,path);
    if (kind === "array") assert.equal(receiver.length,miss ? 0 : 1,path);
    const slot = desc(receiver,key);
    if (kind === "accessor") {
      assert.equal(typeof slot.get,"function",path);
      assert.equal(typeof slot.set,"function",path);
    } else if (kind === "fixed") {
      assert.equal(slot.value,one,path);
      assert.equal(slot.writable,false,path);
    } else if (kind === "typed") {
      assert.notEqual(receiver.buffer,trial.target.buffer,path);
      const wrote = !miss && accepted;
      assert.deepEqual(Array.from(receiver),wrote ? [result()] : Array(other).fill(one),path);
      assert.equal(trial.unboxed,wrote ? (big ? 1 : 2) : 0,path);
      assert.equal(trial.copied,wrote && !big,path);
    } else if (!miss && accepted) {
      assert.equal(slot.value,ctx.value,path);
      assert.ok(slot.writable && slot.enumerable && slot.configurable,path);
    } else assert.equal(slot,undefined,path);
    assert.equal(trial.traps,kind === "proxy" && !miss ? 1 : 0,path);
    trial = undefined;
  }

  function constructor(C) {
    const wrapper = new Proxy(C,{
      construct(target,args,newTarget) {
        assert.equal(newTarget,wrapper,path);
        assert.equal(args.length,1,path);
        const values = Array.from(args[0]);
        if (values[0] === zero) {
          finish();
          const step = rows[group.index++];
          assert.ok(step,path);
          assert.deepEqual(values,Array(step.len).fill(zero),path);
          const view = Reflect.construct(target,args,target);
          trial = {...step,target:view,reflected:false,caught:false,copied:false,unboxed:0,traps:0};
          targetStable();
          return view;
        }
        assert.equal(trial.kind,"typed",path);
        if (values[0] === one) {
          assert.deepEqual(values,Array(trial.other).fill(one),path);
          const view = Reflect.construct(target,args,target);
          receive(view);
          return view;
        }
        // The Number source computes its expected value with a second
        // wrapper and an independent typed construction.
        assert.ok(!big && !miss && trial.accepted && trial.reflected && !trial.copied,path);
        assert.equal(values.length,1,path);
        assert.notEqual(values[0],trial.box,path);
        assert.equal(Reflect.apply(unbox,values[0],[]),scalar,path);
        trial.copied = true;
        const copy = Reflect.construct(target,args,target);
        assert.deepEqual(Array.from(copy),[result()],path);
        return copy;
      }
    });
    return wrapper;
  }

  relay(prim,"valueOf",(fn,self,args) => {
    if (trial) {
      assert.equal(trial.kind,"typed",path);
      assert.equal(args.length,0,path);
      assert.equal(Reflect.apply(unbox,self,[]),scalar,path);
      if (trial.copied) assert.notEqual(self,trial.box,path);
      else assert.equal(self,trial.box,path);
      trial.unboxed++;
    }
    return Reflect.apply(fn,self,args);
  });

  // Both the installation and the final deletion of the escaping
  // prototype accessor are observable at the factory boundary.
  relay(ctx.Object,"defineProperty",(fn,self,args) => {
    if (!group || args[0] !== group.C.prototype) return Reflect.apply(fn,self,args);
    const key = args[1];
    assert.equal(key,(miss ? [1,1.5,-1] : [0])[group.keys.length],path);
    for (const old of group.keys) assert.equal(own(group.C.prototype,old),false,path);
    assert.equal(own(args[0],key),false,path);
    const d = args[2];
    assert.equal(d.configurable,true,path);
    assert.equal(typeof d.get,"function",path);
    assert.equal(typeof d.set,"function",path);
    group.keys.push(key);
    return Reflect.apply(fn,self,args);
  });

  if (chain) {
    relay(ctx.Object,"create",(fn,self,args) => {
      const receiver = Reflect.apply(fn,self,args);
      if (trial && args[0] === trial.target) {
        assert.ok(["proxy","child","closed"].includes(trial.kind),path);
        if (trial.kind === "proxy") trial.base = receiver;
        else receive(receiver);
      }
      return receiver;
    });
    relay(ctx.Object,"setPrototypeOf",(fn,self,args) => {
      const receiver = Reflect.apply(fn,self,args);
      if (trial && args[1] === trial.target) {
        if (trial.kind === "array") assert.ok(Array.isArray(receiver),path);
        else {
          assert.equal(trial.kind,"string",path);
          assert.equal(ctx.String.prototype.valueOf.call(receiver),"",path);
        }
        receive(receiver);
      }
      return receiver;
    });
    ctx.Proxy = new Proxy(ctx.Proxy,{
      construct(C,args) {
        if (trial && trial.kind === "proxy") {
          const [base,handler] = args;
          assert.equal(base,trial.base,path);
          assert.deepEqual(Reflect.ownKeys(handler),["defineProperty"],path);
          relay(handler,"defineProperty",(fn,self,entry) => {
            assert.equal(self,handler,path);
            assert.equal(trial.traps++,0,path);
            assert.equal(entry.length,3,path);
            assert.equal(entry[0],base,path);
            assert.equal(entry[1],String(trial.key),path);
            const d = entry[2];
            assert.equal(d.value,ctx.value,path);
            assert.ok(d.writable && d.enumerable && d.configurable,path);
            assert.equal(own(base,entry[1]),false,path);
            const ret = Reflect.apply(fn,self,entry);
            assert.equal(ret,true,path);
            assert.equal(desc(base,entry[1]).value,ctx.value,path);
            return ret;
          });
          const receiver = Reflect.construct(C,args,C);
          receive(receiver);
          return receiver;
        }
        return Reflect.construct(C,args,C);
      }
    });
    relay(ctx.assert,"throws",(fn,self,args) => {
      if (!trial) return Reflect.apply(fn,self,args);
      assert.equal(trial.kind,"closed",path);
      assert.equal(trial.accepted,false,path);
      assert.equal(args[0],ctx.TypeError,path);
      args[1] = new Proxy(args[1],{
        apply(perform,thisArg,params) {
          try { return Reflect.apply(perform,thisArg,params); }
          catch (error) {
            assert.equal(Object.getPrototypeOf(error),ctx.TypeError.prototype,path);
            assert.equal(trial.caught,false,path);
            trial.caught = true;
            throw error;
          }
        }
      });
      return Reflect.apply(fn,self,args);
    });
  } else {
    relay(ctx.Reflect,"set",(fn,self,args) => {
      if (!trial) return Reflect.apply(fn,self,args);
      assert.equal(args.length,4,path);
      assert.equal(trial.reflected,false,path);
      assert.equal(args[0],trial.target,path);
      assert.equal(args[1],trial.key,path);
      if (trial.kind === "typed") assert.equal(args[3],trial.receiver,path);
      else receive(args[3]);
      if (trial.kind === "typed" && !miss && trial.accepted) {
        trial.box = args[2];
        assert.equal(Reflect.apply(unbox,trial.box,[]),scalar,path);
        assert.equal(trial.unboxed,0,path);
      } else assert.equal(args[2],ctx.value,path);
      trial.reflected = true;
      const ret = Reflect.apply(fn,self,args);
      assert.equal(ret,trial.accepted,path);
      targetStable();
      return ret;
    });
  }

  relay(ctx,helper,(fn,self,args) => {
    assert.equal(calls++,0,path);
    assert.equal(args.length,3,path);
    assert.equal(args[1],null,path);
    assert.deepEqual(Array.from(args[2]),["passthrough"],path);
    args[0] = new Proxy(args[0],{
      apply(body,thisArg,pair) {
        const expected = roster[visits++];
        assert.equal(group,undefined,path);
        assert.equal(pair.length,2,path);
        assert.equal(pair[0],expected.ctor,path);
        assert.equal(pair[1].name,expected.name,path);
        group = {C:pair[0],index:0,keys:[]};
        const outcome = Reflect.apply(body,thisArg,[constructor(group.C),pair[1]]);
        assert.equal(outcome,undefined,path);
        finish();
        assert.equal(group.index,rows.length,path);
        assert.deepEqual(group.keys,miss ? [1,1.5,-1] : [0],path);
        for (const old of group.keys) assert.equal(own(group.C.prototype,old),false,path);
        group = undefined;
        return outcome;
      }
    });
    return Reflect.apply(fn,self,args);
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(calls,1,path);
    assert.equal(visits,roster.length,path);
    assert.equal(group,undefined,path);
    assert.equal(ctx.valueOfCalls,0,path);
  };
}
