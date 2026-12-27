// Each expected sequence is also a kernel-checked Lean theorem.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

const source = readFileSync(new URL("ObjectProxyControls.lean",import.meta.url),"utf8");
const outcomes = new Map([...source.matchAll(/^theorem (\w+)_check : \1 = (\[.*\]) := by kernel_rfl$/gm)]
  .map(([,name,events])=>[name,JSON.parse(events)]));
const frozen = value => Object.defineProperty({},"x",{value,enumerable:true});
const trap = (log,name,fn,target={}) => new Proxy(target,{
  get [name]() { log.push("lookup"); return fn; }
});
function keys(log,obj,reported) {
  Reflect.ownKeys(trap(log,"ownKeys",()=>{
    log.push("keys");return reported;
  },obj));
  log.push("keys returned");
}
const tests = {
  duplicate: log=>keys(log,{},["x","x"]),
  omitted: log=>keys(log,frozen(1),[]),
  extra: log=>keys(log,Object.preventExtensions({}),["x"]),
  hidden(log) {
    const p=trap(log,"getOwnPropertyDescriptor",t=>{
      Object.preventExtensions(t); log.push("closed");
    },{x:1});
    Object.getOwnPropertyDescriptor(p,"x");
    log.push("hidden");
  },
  conversion(log) {
    const target = {};
    const p=trap(log,"getOwnPropertyDescriptor",t=>{
      log.push("report");
      return { get enumerable() { Object.preventExtensions(t);log.push("convert");return true; },
        value:1,configurable:true };
    },target);
    const d=Object.getOwnPropertyDescriptor(p,"x");
    log.push(!Object.isExtensible(target) && d.value===1 && d.configurable &&
      d.enumerable && !d.writable ? "snapshot":"wrong");
  },
  refused(log) {
    const p=trap(log,"set",()=>{log.push("refuse");return false;},frozen(+0));
    log.push(String(Reflect.set(p,"x",1)));
  },
  strictRefused(log) {
    const p=trap(log,"set",()=>{log.push("refuse");return false;},frozen(+0));
    Object.assign(p,{x:1});
    log.push("assigned");
  },
  afterSet(log) {
    const p=trap(log,"set",t=>{
      Object.defineProperty(t,"x",{value:+0,enumerable:true});log.push("lock");return true;
    });
    log.push(String(Reflect.set(p,"x",-0)));
  },
  acceptsNaN(log) {
    const p=trap(log,"set",()=>{log.push("accept");return true;},frozen(NaN));
    log.push(String(Reflect.set(p,"x",NaN)));
  },
  noGetter(log) {
    const t=Object.defineProperty({},"x",{set(v){},enumerable:true});
    const p=trap(log,"get",()=>{log.push("read");return 1;},t);
    Reflect.get(p,"x");
    log.push("got");
  },
  afterRead(log) {
    const p=trap(log,"get",t=>{
      Object.defineProperty(t,"x",{value:+0,enumerable:true});log.push("lock");return 1;
    });
    Reflect.get(p,"x");
    log.push("got");
  },
  forwarded(log) {
    const t={set x(value){log.push(this===p?"proxy":"wrong receiver");}};
    const p=new Proxy(t,{get set(){log.push("set");}});
    log.push(String(Reflect.set(p,"x",1)));
  },
  forwardedDefine(log) {
    const t={};
    const p=new Proxy(t,{
      get set(){log.push("set");},
      get getOwnPropertyDescriptor(){log.push("own");},
      get defineProperty(){log.push("define");}
    });
    const accepted=Reflect.set(p,"x",1);
    const d=Object.getOwnPropertyDescriptor(t,"x");
    log.push(accepted&&d.value===1&&d.writable&&d.enumerable&&d.configurable?"created":"wrong");
  },
  revoked(log) {
    const p=Proxy.revocable({},{});
    p.revoke();
    log.push(String(Reflect.set({},"x",1,p.proxy)));
  },
  explicitUndefined(log) { log.push(String(Reflect.set({},"x",1,undefined))); },
  lookupThrows(log) {
    const p=new Proxy({},{get set(){log.push("throw");throw 1;}});
    log.push(String(Reflect.set(p,"x",1)));
  },
  switched(log) {
    const target={};
    const proto={set x(v){log.push(this===target?"inherited":"wrong");}};
    const returned=Object.assign(target,{["__proto__"]:proto,x:1});
    log.push(returned===target&&Object.getPrototypeOf(target)===proto&&!Reflect.ownKeys(target).length?
      "switched":"wrong prototype");
  },
  cycle(log) {
    const target={};
    try { Object.assign(target,{x:1,["__proto__"]:target,y:1}); }
    catch (error) { log.push(error.name); }
    if(Object.getPrototypeOf(target)===Object.prototype &&
      target.x===1 && Reflect.ownKeys(target).length===1)log.push("prefix");
  },
  sameClosed(log) {
    const t=Object.preventExtensions(Object.create(null)),p={};
    log.push(String(Reflect.setPrototypeOf(t,null)),String(Reflect.setPrototypeOf(t,p)));
    Object.setPrototypeOf(t,p);
    log.push("ok");
  },
  proxyPrototype(log) {
    const p=trap(log,"setPrototypeOf",t=>{Object.preventExtensions(t);log.push("closed");return true;});
    log.push(String(Reflect.setPrototypeOf(p,{})));
  },
  snapshot(log) {
    const source={
      get x(){delete this.y;Object.defineProperty(this,"z",{enumerable:false});
        this.w=1;log.push("recheck");return 1;},y:1,z:1
    };
    const target=Object.assign({},source);
    log.push(target.x===1&&Reflect.ownKeys(target).length===1?"x":"wrong");
  }
};

// A matching Lean theorem fixes each input, trap sequence, completion and
// final target descriptor. Results here come from actual native proxies.
function integrityEvents(shape, operation, level, behavior) {
  const log = [];
  const obj = {};
  switch (shape) {
    case "openData": case "closedData":
      Object.assign(obj, { x: 1, y: 1 });
      if (shape === "closedData") Object.preventExtensions(obj);
      break;
    case "fixedData":
      Object.defineProperty(obj, "x", { value: 1, enumerable: true, writable: true });
      break;
    case "frozenData": Object.freeze(Object.assign(obj, { x: 1 })); break;
    case "getter":
      Object.defineProperty(obj, "x", {
        get() { throw Error("integrity operation invoked a getter"); },
        enumerable: true, configurable: true,
      });
      break;
    case "empty": break;
    default: throw Error("unknown target shape");
  }
  const callbacks = {
    preventExtensions(target) {
      log.push("prevent");
      if (behavior === "lie") return true;
      if (behavior === "refuse") return false;
      if (behavior === "throwFirst") throw 1;
      const result = Reflect.preventExtensions(target);
      return behavior !== "refuseClosed" && result;
    },
    isExtensible(target) {
      log.push("extensible");
      if (behavior === "throwCheck") throw 1;
      if (behavior === "closeOnCheck") Reflect.preventExtensions(target);
      const result = Reflect.isExtensible(target);
      return behavior === "lieExtensible" ? !result : result;
    },
    ownKeys(target) {
      log.push("keys");
      if (behavior === "throwKeys") throw 1;
      if (behavior === "duplicate") return ["x", "x"];
      if (behavior === "lostKey") return ["x"];
      const keys = Reflect.ownKeys(target);
      return behavior === "extraKey" ? keys.concat("z") : keys;
    },
    getOwnPropertyDescriptor(target, k) {
      log.push("own:" + k);
      if (behavior === "throwOwn") throw 1;
      if (behavior === "hide") return undefined;
      if (behavior === "vanished") Reflect.deleteProperty(target, "y");
      return Reflect.getOwnPropertyDescriptor(target, k);
    },
    defineProperty(target, k, d) {
      assert.equal(d.configurable, false);
      const freeze = Object.hasOwn(d, "writable");
      assert.deepEqual(Object.keys(d).sort(), freeze ? ["configurable", "writable"] : ["configurable"]);
      if (freeze) assert.equal(d.writable, false);
      log.push("define:" + k + (freeze ? ":freeze" : ":seal"));
      if (behavior === "unchanged") return true;
      if (behavior === "failedSecond" && k === "y") return false;
      if (behavior === "throwSecond" && k === "y") throw 1;
      const result = Reflect.defineProperty(target, k, behavior === "dropWrite" ? { configurable: false } : d);
      if (behavior === "throwAfterWrite") throw 1;
      return result;
    },
  };
  const names = {
    preventExtensions: "prevent", isExtensible: "extensible", ownKeys: "keys",
    getOwnPropertyDescriptor: "own", defineProperty: "define",
  };
  const handler = {};
  for (const [name, tag] of Object.entries(names)) {
    Object.defineProperty(handler, name, {
      get() {
        log.push("?" + tag);
        if (behavior === "revokeLookup") revoke();
        if (behavior === "absent") return undefined;
        return function (...args) {
          assert.equal(this, handler);
          assert.equal(args[0], obj);
          return callbacks[name](...args);
        };
      },
    });
  }
  const { proxy, revoke } = Proxy.revocable(obj, handler);
  if (behavior === "revoked") revoke();
  const method = operation === "set"
    ? (level === "frozen" ? Object.freeze : Object.seal)
    : (level === "frozen" ? Object.isFrozen : Object.isSealed);
  try {
    const result = method(proxy);
    log.push(result === proxy ? "self" : String(result));
  } catch (error) {
    if (error === 1) log.push("thrown");
    else if (error instanceof TypeError) log.push("TypeError");
    else throw error;
  }
  log.push(Reflect.isExtensible(obj) ? "open" : "closed");
  for (const k of ["x", "y"]) {
    const d = Reflect.getOwnPropertyDescriptor(obj, k);
    if (!d) log.push("-");
    else {
      assert.equal(d.enumerable, true);
      if ("value" in d) assert.equal(d.value, 1);
      log.push((d.get ? "a" : d.writable ? "w" : "r") + (d.configurable ? "+" : "-"));
    }
  }
  return log;
}

function compareIntegrity() {
  const input = readFileSync(new URL("ObjectIntegrityProxyControls.lean", import.meta.url), "utf8");
  const pattern = /^theorem (\w+) : probe \.(\w+) \(\.(set|check) \.(sealed|frozen)\) \.(\w+) =\s+(\[.*\]) := by kernel_rfl$/gm;
  const checks = [...input.matchAll(pattern)];
  assert.equal(checks.length, 48);
  for (const [, id, shape, op, level, b, expected] of checks) {
    assert.deepEqual(integrityEvents(shape, op, level, b), JSON.parse(expected), id);
  }
  return checks.length;
}

export function compareProxies() {
  assert.deepEqual(Object.keys(tests), [...outcomes.keys()]);
  assert.equal(outcomes.size, 21);
  for (const [name, test] of Object.entries(tests)) {
    const log = [];
    try { test(log); }
    catch (error) {
      if (error === 1) log.push("thrown");
      else if (error instanceof TypeError) log.push("TypeError");
      else throw error;
    }
    assert.deepEqual(log, outcomes.get(name), name);
  }
  return outcomes.size + compareIntegrity();
}
