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
  return outcomes.size;
}
