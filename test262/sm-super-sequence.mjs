import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";

const cases = new Map([
  ["test/staging/sm/class/superPropOrdering.js",{"sha256":"0b5d0010120def624d5eea23b5e169cfd7ae5dbaa60ba1d5f1596d661041a019","kind":"both","probes":7,"profile":"smSuperSequence"}],
]);

const expected = [1,2,5,0,undefined,true,"Of course, of course!"];

function monitor(ctx,{path},spec) {
  const events = [], values = [];
  let owner, base, getterReceiver;
  const originalSet = ctx.Object.setPrototypeOf;
  const originalDefine = ctx.Object.defineProperty;
  const finishThrows = observeClassThrows(ctx,path,[ctx.TypeError],
    () => events.push("try"));
  ctx.Object.setPrototypeOf = new Proxy(originalSet,{apply(fn,self,args) {
    assert.equal(self,ctx.Object,path);
    assert.equal(args.length,2,path);
    const target = args[0], to = args[1];
    if (!owner) {
      owner = target;
      base = Object.getPrototypeOf(owner);
      assert.equal(typeof base.method,"function",path);
    }
    assert.equal(target,owner,path);
    assert.equal(Object.getPrototypeOf(target),to === null ? base : null,path);
    assert.equal(to,to === null ? null : base,path);
    const got = Reflect.apply(fn,self,args);
    assert.equal(got,target,path);
    assert.equal(Object.getPrototypeOf(target),to,path);
    events.push(to === null ? "sever" : "reset");
    return got;
  }});
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{apply(fn,self,args) {
    assert.equal(self,ctx.assert,path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],expected[values.length],path);
    assert.equal(args[1],args[0],path);
    assert.equal(Object.getPrototypeOf(owner),[0,2].includes(values.length) ? null : base,path);
    assert.equal(Object.hasOwn(base,"horse"),false,path);
    assert.equal(Object.hasOwn(base,"piggy"),false,path);
    assert.equal(typeof base.method,"function",path);
    const got = Reflect.apply(fn,self,args);
    assert.equal(got,undefined,path);
    values.push(args[0]);
    events.push("same");
    return got;
  }});
  ctx.Object.defineProperty = new Proxy(originalDefine,{apply(fn,self,args) {
    assert.equal(self,ctx.Object,path);
    assert.equal(args.length,3,path);
    assert.equal(args[0],base,path);
    const k = args[1], desc = args[2];
    assert.ok(k === "piggy" || k === "horse",path);
    assert.equal(Object.hasOwn(base,k),false,path);
    assert.equal(Object.hasOwn(base,"piggy"),false,path);
    assert.equal(desc.configurable,true,path);
    assert.equal(Object.hasOwn(desc,"get"),k === "horse",path);
    assert.equal(desc.set.name,"set",path);
    // The script never observes the accessor functions as values.
    // Preserve their this and arguments while counting actual invocations.
    const setter = new Proxy(desc.set,{apply(f,x,a) {
      events.push("unexpected-set");
      return Reflect.apply(f,x,a);
    }});
    const getter = k === "horse" ? new Proxy(desc.get,{apply(f,x,a) {
      assert.equal(a.length,0,path);
      assert.equal(Object.getPrototypeOf(x),owner,path);
      assert.equal(x.piggy,true,path);
      assert.equal(Object.hasOwn(x,"horse"),false,path);
      assert.equal(Object.getOwnPropertyDescriptor(base,"horse").get,getter,path);
      getterReceiver = x;
      const s = Reflect.apply(f,x,a);
      assert.equal(s,"Of course",path);
      events.push("get");
      return s;
    }}) : undefined;
    const watched = new Proxy(desc,{get(target,key,receiver) {
      if (key === "set") return setter;
      if (key === "get") return getter;
      return Reflect.get(target,key,receiver);
    }});
    const got = Reflect.apply(fn,self,[base,k,watched]);
    assert.equal(got,base,path);
    const d = Object.getOwnPropertyDescriptor(base,k);
    assert.equal(d.configurable,true,path);
    assert.equal(d.enumerable,false,path);
    assert.equal(d.get,getter,path);
    assert.equal(d.set,setter,path);
    events.push(k);
    return got;
  }});
  return (result,stopped) => {
    ctx.Object.setPrototypeOf = originalSet;
    ctx.Object.defineProperty = originalDefine;
    finishThrows();
    assert.equal(result,undefined,path);
    if (stopped) {
      assert.deepEqual(values,[1,2],path);
      assert.deepEqual(events,["try","sever","reset","sever","same","reset","same","sever"],path);
      assert.equal(getterReceiver,undefined,path);
      return;
    }
    assert.equal(values.length,spec.probes,path);
    assert.deepEqual(values,expected,path);
    assert.deepEqual(events,["try","sever","reset","sever","same","reset","same","sever",
      "same","reset","same","same","piggy","horse","get","same","same"],path);
    const get = k => new Script(k).runInContext(ctx,{timeout:1000});
    const x = get("instance");
    assert.equal(x,getterReceiver,path);
    assert.equal(Object.getPrototypeOf(x),owner,path);
    assert.equal(owner,get("derived").prototype,path);
    assert.equal(base,get("base").prototype,path);
    assert.equal(Object.getPrototypeOf(owner),base,path);
    const own = {methodCalled:2,prop:5,prop1:0,piggy:true,horse:expected[6]};
    assert.deepEqual(Reflect.ownKeys(x),Object.keys(own),path);
    for (const [k,value] of Object.entries(own)) {
      assert.equal(Object.hasOwn(base,k),false,path);
      assert.equal(Object.hasOwn(owner,k),false,path);
      const d = Object.getOwnPropertyDescriptor(x,k);
      assert.equal(d.value,value,path);
      assert.ok(d.enumerable && d.configurable && d.writable,path);
    }
    assert.equal("prop2" in x,false,path);
  };
}

export const superSequencePath = "test/staging/sm/class/superPropOrdering.js";
export const superSequenceDigest = cases.get(superSequencePath).sha256;
export const superSequenceMessage = "Cannot set properties of null (setting 'prop')";

export function validateSuperSequence(row,profile) {
  const {path} = row;
  assert.equal(path,superSequencePath);
  const record = cases.get(path);
  assert.equal(profile,record.profile,path);
  assert.equal(row.sha256,record.sha256,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

function stoppedState(ctx,path) {
  const read = name => new Script(name).runInContext(ctx,{timeout:1000});
  const instance = read("instance"), owner = read("derived").prototype, base = read("base").prototype;
  assert.equal(Object.getPrototypeOf(instance),owner,path);
  assert.equal(Object.getPrototypeOf(owner),null,path);
  assert.equal(Object.getPrototypeOf(base),ctx.Object.prototype,path);
  assert.equal(Object.getPrototypeOf(read("derived")),read("base"),path);
  assert.equal(Object.hasOwn(base,"method"),true,path);
  assert.equal(typeof base.method,"function",path);
  assert.deepEqual(Reflect.ownKeys(instance),["methodCalled"],path);
  const count = Object.getOwnPropertyDescriptor(instance,"methodCalled");
  assert.equal(count.value,2,path);
  assert.ok(count.enumerable && count.configurable && count.writable,path);
  for (const key of ["prop","prop1","prop2","piggy","horse"]) {
    assert.equal(key in instance,false,path);
    assert.equal(key in base,false,path);
  }
}

export function observeSuperSequence(row,source,harness,mode) {
  const {path} = row;
  validateSuperSequence(row,"smSuperSequence");
  assert.equal(sha256(source),row.sha256,path);
  assert.ok(row.modes.includes(mode),path);
  const spec = cases.get(path);
  const strict = mode === "strict";
  const prefix = strict ? '"use strict";\n' : "";
  const options = {timeout:1000};
  const init = () => {
    const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
    for (const name of row.harness)
      new Script(harness.get(name),{filename:name}).runInContext(ctx,options);
    return ctx;
  };
  // The unchanged original and the monitored copy must stop at the
  // same assignment and in the same state after the third sever.
  for (const hooked of [false,true]) {
    const ctx = init();
    const finish = hooked ? monitor(ctx,row,spec) : undefined;
    const original = new Script(prefix + source,{filename:path});
    const type = ctx.TypeError;
    const frame = "at derived.testElemAssign (" + path + ":" + (strict ? 34 : 33) + ":38)";
    const caller = "at " + path + ":" + (strict ? 91 : 90) + ":10";
    assert.throws(() => original.runInContext(ctx,options),e =>
      e instanceof type && Object.getPrototypeOf(e) === type.prototype && e.constructor === type &&
      e.message === superSequenceMessage && e.stack.includes(frame) && e.stack.includes(caller),path);
    finish?.(undefined,true);
    stoppedState(ctx,path);
  }

  // Independent control only. ES2025 MakeSuperPropertyReference records
  // the current base before ruin(), and PutValue uses that saved base
  // with the original receiver. A false [[Set]] in strict code also throws.
  const assignment = 'super["prop"] = ruin();';
  assert.equal(source.split(assignment).length,2,path);
  const control = source.replace(assignment,
    'const saved = Object.getPrototypeOf(derived.prototype);' +
    'if (!Reflect.set(saved,"prop",ruin(),this)) throw new TypeError();');
  const ctx = init();
  const finish = monitor(ctx,row,spec);
  finish(new Script(prefix + control,{filename:"control/"+path}).runInContext(ctx,options),false);
  return 1;
}
