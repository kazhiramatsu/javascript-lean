import assert from "node:assert/strict";
import { immutableBufferVM } from "./immutable-buffer-vm.mjs";
import { Script } from "node:vm";

const cases = new Map([
  ["test/built-ins/ArrayBuffer/prototype/immutable/return-immutable.js",{"sha256":"20687c2fe1f12d4ed71907da1d967dc667c1c8eb5837366b0f54164e25080227","kind":"return-immutable","profile":"typedImmutableBufferDetach","shared":false,"probes":3,"key":"immutable","detaches":1,"features":["ArrayBuffer","immutable-arraybuffer"],"includes":["detachArrayBuffer.js"]}],
  ["test/built-ins/ArrayBuffer/prototype/resize/this-is-immutable-arraybuffer-object.js",{"sha256":"96d5fbecd031da888d635168f40fb61f30a6747e855c9f97ad5d9f5de5583cd7","kind":"this-is-immutable-arraybuffer-object","profile":"typedImmutableBufferProtect","shared":false,"probes":3,"key":"resize","detaches":0,"features":["resizable-arraybuffer","immutable-arraybuffer"],"includes":["compareArray.js"]}],
  ["test/built-ins/ArrayBuffer/prototype/transfer/this-is-immutable-arraybuffer.js",{"sha256":"8e878d7d88b0d05a7b7c216e5c0ffdbce3947b6174b2340c125a7979516f1e78","kind":"this-is-immutable-arraybuffer","profile":"typedImmutableBufferProtect","shared":false,"probes":3,"key":"transfer","detaches":0,"features":["arraybuffer-transfer","immutable-arraybuffer"],"includes":["compareArray.js"]}],
  ["test/built-ins/ArrayBuffer/prototype/transferToFixedLength/this-is-immutable-arraybuffer.js",{"sha256":"bd4412932b8b275a586f3ade801bef720c4672a677741c73b8cf0c842c1eb7c6","kind":"this-is-immutable-arraybuffer","profile":"typedImmutableBufferProtect","shared":false,"probes":3,"key":"transferToFixedLength","detaches":0,"features":["arraybuffer-transfer","immutable-arraybuffer"],"includes":["compareArray.js"]}],
  ["test/built-ins/ArrayBuffer/prototype/transferToImmutable/this-is-not-detachable.js",{"sha256":"9e92522bc878f489a7aaff3ad8f55ddabafc2ecf577be2c27a2d6224e769b0c8","kind":"this-is-not-detachable","profile":"typedImmutableBufferReentry","shared":false,"probes":6,"key":"transferToImmutable","detaches":2,"features":["immutable-arraybuffer"],"includes":["compareArray.js","detachArrayBuffer.js"]}],
]);

// DetachArrayBuffer is idempotent for the already detached ordinary source.
// Using transfer() unconditionally would introduce a spurious TypeError.
function prepare(ctx,spec,path) {
  if (!spec.detaches) return;
  const history = new Script(`(() => {
    const proto = ArrayBuffer.prototype, get = Object.getOwnPropertyDescriptor;
    const apply = Reflect.apply, transfer = proto.transfer;
    const detached = get(proto,"detached").get, immutable = get(proto,"immutable").get;
    const events = [];
    Object.defineProperty(globalThis,"$262",{value:Object.freeze({
      detachArrayBuffer(x) {
        if (apply(immutable,x,[])) throw new TypeError("immutable");
        const prior = apply(detached,x,[]);
        if (!prior) apply(transfer,x,[0]);
        events.push([x,prior,apply(detached,x,[]),x.byteLength]);
      }
    })});
    return () => events;
  })()`).runInContext(ctx,{timeout:1000});
  return () => {
    const events = history();
    assert.equal(events.length,spec.detaches,path);
    const repeat = spec.key === "immutable";
    const ids = repeat ? [ctx.ab] : [ctx.detached,ctx.becomesDetached];
    ids.forEach((x,i) => {
      assert.equal(events[i][0],x,path);
      assert.deepEqual([...events[i]].slice(1),[repeat,true,0],path);
    });
  };
}

function instrument(ctx,spec,path) {
  const proto = ctx.ArrayBuffer.prototype;
  const desc = k => Object.getOwnPropertyDescriptor(proto,k);
  const snapshot = ["detached","immutable","resizable","byteLength","maxByteLength"]
    .map(k => desc(k).get);
  const state = b => snapshot.map(get => Reflect.apply(get,b,[]));
  const queried = spec.key === "immutable";
  const reentered = spec.key === "transferToImmutable";
  const getState = [false,false,false,1,1], detached = [true,false,false,0,0];
  const frozen = n => [false,true,false,n,n];
  const checks = [], reads = [], converted = new WeakSet();
  let active;
  const d = desc(spec.key), field = queried ? "get" : "value";
  const operation = new Proxy(d[field],{apply(fn,self,args) {
    if (queried) {
      const value = Reflect.apply(fn,self,args);
      reads.push({self,value,args:[...args],state:state(self)});
      return value;
    }
    // Building the frozen control from a fresh source performs its own successful move.
    if (!active) {
      assert.ok(reentered,path);
      assert.equal(args.length,0,path);
      assert.deepEqual(state(self),[false,false,false,8,8],path);
      const value = Reflect.apply(fn,self,args);
      reads.push({self,value,state:state(self)});
      return value;
    }
    assert.equal(active.receiver,undefined,path);
    active.receiver = self;
    active.args = [...args];
    active.before = state(self);
    active.steps = [];
    const x = args[0];
    if (x !== null && typeof x === "object" && !converted.has(x)) {
      converted.add(x);
      const old = Object.getOwnPropertyDescriptor(x,"valueOf");
      assert.equal(typeof old.value,"function",path);
      const value = new Proxy(old.value,{apply(call,receiver,a) {
        assert.equal(receiver,x,path);
        assert.equal(a.length,0,path);
        const now = active.receiver;
        const before = state(now);
        const arr = ctx.calls;
        assert.equal(arr.length,0,path);
        const n = Reflect.apply(call,receiver,a);
        assert.equal(arr,ctx.calls,path);
        assert.deepEqual([...arr],["newLength.valueOf"],path);
        active.steps.push({n,before,after:state(now),arr});
        return n;
      }});
      Object.defineProperty(x,"valueOf",{...old,value});
    }
    try {
      return Reflect.apply(fn,self,args);
    } catch (err) {
      assert.equal(Object.getPrototypeOf(err),ctx.TypeError.prototype,path);
      active.threw = true;
      active.after = state(self);
      throw err;
    }
  }});
  Object.defineProperty(proto,spec.key,{...d,[field]:operation});
  const names = queried ? ["sameValue"] : ["throws","compareArray"];
  for (const name of names) {
    ctx.assert[name] = new Proxy(ctx.assert[name],{apply(fn,self,args) {
      const e = {name,parameters:[...args]};
      checks.push(e);
      if (name === "throws") {
        assert.equal(args[0],ctx.TypeError,path);
        assert.equal(typeof args[1],"function",path);
        active = e;
      }
      if (name === "compareArray") {
        assert.equal(args[0],ctx.calls,path);
        for (const a of [args[0],args[1]])
          assert.equal(Object.getPrototypeOf(a),ctx.Array.prototype,path);
      }
      try {
        const answer = Reflect.apply(fn,self,args);
        e.returned = true;
        return answer;
      } finally { if (name === "throws") active = undefined; }
    }});
  }

  return () => {
    assert.ok(checks.every(c => c.returned),path);
    if (queried) {
      assert.equal(reads.length,3,path);
      assert.equal(checks.length,3,path);
      assert.notEqual(ctx.ab,ctx.iab,path);
      for (let i=0; i<3; i++) {
        const o = reads[i], expected = i === 1;
        assert.equal(o.self,expected ? ctx.iab : ctx.ab,path);
        assert.equal(o.value,expected,path);
        assert.equal(o.args.length,0,path);
        assert.deepEqual(o.state,[getState,frozen(1),detached][i],path);
        assert.deepEqual(checks[i].parameters,[expected,expected],path);
      }
      return checks.length;
    }
    const labels = ["detached ArrayBuffer","immutable ArrayBuffer","becomes detached"];
    const seen = new Set();
    const compare = (c,calls,message) => {
      assert.equal(c.name,"compareArray",path);
      const [actual,expected,msg] = c.parameters;
      assert.deepEqual([...actual],calls,path);
      assert.deepEqual([...expected],calls,path);
      assert.equal(msg,message,path);
      assert.ok(!seen.has(actual),path);
      seen.add(actual);
    };
    const rejected = (c,target,before,after) => {
      assert.equal(c.name,"throws",path);
      assert.equal(c.threw,true,path);
      assert.equal(c.receiver,target,path);
      assert.deepEqual(c.before,before,path);
      assert.deepEqual(c.after,after,path);
      assert.deepEqual(state(target),after,path);
    };
    const hook = (c,arr) => {
      assert.equal(c.args.length,1,path);
      assert.equal(c.steps.length,1,path);
      const [s] = c.steps;
      assert.equal(s.arr,arr,path);
      assert.equal(s.n,1,path);
      assert.deepEqual(s.before,c.before,path);
      assert.deepEqual(s.after,c.after,path);
    };
    if (reentered) {
      assert.equal(reads.length,1,path);
      assert.equal(reads[0].value,ctx.immutable,path);
      assert.deepEqual(reads[0].state,detached,path);
      assert.equal(ctx.i,2,path);
      assert.equal(checks.length,6,path);
      const targets = [ctx.detached,ctx.immutable,ctx.becomesDetached];
      assert.equal(new Set([...targets,reads[0].self]).size,4,path);
      for (let i=0; i<3; ++i) {
        const a = checks[2*i], b = checks[2*i+1];
        const before = [detached,frozen(8),[false,false,false,8,8]][i];
        rejected(a,targets[i],before,i===2 ? detached : before);
        assert.equal(a.parameters[2],labels[i],path);
        if (i<2) assert.equal(a.args[0],ctx.newLength,path);
        else assert.notEqual(a.args[0],ctx.newLength,path);
        hook(a,b.parameters[0]);
        compare(b,["newLength.valueOf"],"["+labels[i]+"] Must read arguments before verifying detachability.");
      }
    } else {
      assert.equal(reads.length,0,path);
      assert.equal(checks.length,3,path);
      const [a,b,c] = checks, early = spec.key === "resize";
      for (const x of [a,b]) {
        rejected(x,ctx.ab,frozen(4),frozen(4));
        assert.equal(x.parameters.length,2,path);
      }
      assert.deepEqual(a.args,early ? [0] : [],path);
      assert.equal(a.steps.length,0,path);
      assert.equal(b.args.length,1,path);
      assert.equal(typeof b.args[0].valueOf,"function",path);
      if (early) assert.equal(b.steps.length,0,path);
      else hook(b,ctx.calls);
      compare(c,early ? [] : ["newLength.valueOf"],early ?
        "Must verify internal slots before reading newLength." :
        "Must read newLength before verifying mutability.");
    }
    return checks.length;
  };
}

export const { identify:typedImmutableBufferProtectProfile, metadata:typedImmutableBufferProtectMetadata,
  observe:observeTypedImmutableBufferProtect } = immutableBufferVM(import.meta.url,cases,instrument,prepare);
