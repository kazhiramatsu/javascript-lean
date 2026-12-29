import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, select, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/BigInt/parseInt/nonexistent.js",{"sha256":"b3f7affc58ef202613443c76d109459e7b5d763273dfbaa5bb72d05c186b5f4f","kind":"missing","probes":1,"profile":"scalarConstructor"}],
  ["test/built-ins/Boolean/prototype/S15.6.3.1_A2.js",{"sha256":"bbb4bde52e280f64148d32ece0c82cdd029d6d74c8874a32ff5ed4df243af8c4","kind":"write","probes":2,"profile":"scalarConstructorProbe"}],
  ["test/built-ins/Boolean/prototype/S15.6.3.1_A3.js",{"sha256":"99bf4f543ed6d08ebd86aa1014f78d40f1a3ace382a6045d012cb5b2d20fe70a","kind":"delete","probes":2,"profile":"scalarConstructorStrict"}],
  ["test/built-ins/Boolean/prototype/S15.6.3.1_A4.js",{"sha256":"77ef77fd35e24381f869cd7e05ef880eea04c2da97470b66f23c165a81a2116f","kind":"hidden","probes":1,"profile":"scalarConstructor"}],
]);

const core = "scalarConstructor", probe = core+"Probe", strict = core+"Strict";

const gates = new Map([core,probe,strict].map(profile => {
  const helpers = new Map(scripts);
  const includes = [];
  if (profile !== core) {
    includes.push("propertyHelper.js");
    helpers.set("propertyHelper.js","e2c648048dd2e51b393f1a65391d7348e148ac3646b38f34ae169790f513692e");
  }
  const modes = profile === strict ? ["strict"] : ["sloppy","strict"];
  const flags = profile === strict ? ["onlyStrict"] : [];
  return [profile,pinned(select(cases,profile),new Map([[profile,{modes,flags,includes}]]),helpers)];
}));
export function verifyEval(row,profile,harness) {
  return gates.get(profile)?.verifyEval(row,profile,harness) ?? false;
}
export function permitsEval(row,profile) {
  return gates.get(profile)?.permitsEval(row,profile) ?? false;
}

function track(holder,key,apply) {
  const d=Object.getOwnPropertyDescriptor(holder,key);
  assert.equal(typeof d?.value,"function");
  Object.defineProperty(holder,key,{...d,value:new Proxy(d.value,{apply})});
}


function capture(ctx,path,spec,instrument) {
  const {Boolean:C, BigInt:B, Object:O, Function:F, TypeError:E} = ctx;
  const P = C.prototype, method = O.prototype;
  const events = [], probes = [];
  const owns = Object.hasOwn, apply = Reflect.apply;
  function constant() {
    const d = Object.getOwnPropertyDescriptor(C,"prototype");
    assert.equal(d.value,P,path);
    assert.equal(d.enumerable,false,path);
    assert.equal(d.writable,false,path);
    assert.equal(d.configurable,false,path);
  }
  constant();
  assert.equal(Object.getPrototypeOf(C),F.prototype,path);
  assert.equal(Object.getPrototypeOf(B),F.prototype,path);
  assert.equal(Object.getPrototypeOf(F.prototype),method,path);
  assert.equal(Object.getPrototypeOf(method),null,path);
  assert.equal(owns(ctx,"x"),false,path);
  if (instrument && (spec.kind === "missing" || spec.kind === "hidden")) {
    const own = spec.kind === "missing";
    track(method,own ? "hasOwnProperty" : "propertyIsEnumerable",(fn,self,args) => {
      const answer = apply(fn,self,args);
      if (self === (own ? B : C)) {
        assert.equal(args.length,1,path);
        assert.equal(args[0],own ? "parseInt" : "prototype",path);
        assert.equal(answer,false,path);
        events.push("test");
      }
      return answer;
    });
    track(ctx.assert,"notSameValue",() => assert.fail(path+" unexpected loop visit"));
    track(ctx,"assert",(fn,self,args) => {
      assert.equal(args[0],true,path);
      const result = apply(fn,self,args);
      events.push("assert");
      probes.push("assert");
      return result;
    });
  }
  if (instrument && spec.kind === "write") {
    track(ctx,"verifyNotWritable",(fn,self,args) => {
      assert.equal(args.length,4,path);
      assert.equal(args[0],C,path);
      assert.deepEqual([...args].slice(1),["prototype",null,1],path);
      assert.equal(ctx.x,P,path);
      const answer = apply(fn,self,args);
      constant();
      events.push("write");
      probes.push("verifyNotWritable");
      return answer;
    });
    track(ctx.assert,"sameValue",(fn,self,args) => {
      assert.equal(args[0],P,path);
      assert.equal(args[1],P,path);
      const answer = apply(fn,self,args);
      events.push("same");
      probes.push("sameValue");
      return answer;
    });
  }
  if (instrument && spec.kind === "delete") {
    track(ctx,"verifyNotConfigurable",(fn,self,args) => {
      assert.equal(args.length,2,path);
      assert.equal(args[0],C,path);
      assert.equal(args[1],"prototype",path);
      const result = apply(fn,self,args);
      constant();
      events.push("verify");
      probes.push("verifyNotConfigurable");
      return result;
    });
    track(ctx.assert,"throws",(fn,self,args) => {
      assert.equal(args[0],E,path);
      args[1] = new Proxy(args[1],{apply(remove,receiver,list) {
        assert.equal(list.length,0,path);
        try {
          apply(remove,receiver,list);
        } catch (e) {
          assert.equal(Object.getPrototypeOf(e),E.prototype,path);
          assert.equal(e.constructor,E,path);
          constant();
          events.push("typeError");
          throw e;
        }
        assert.fail(path+" delete succeeded");
      }});
      const answer = apply(fn,self,args);
      events.push("caught");
      probes.push("throws");
      return answer;
    });
  }
  return result => {
    assert.equal(result,undefined,path);
    constant();
    if (spec.kind === "missing") {
      assert.equal(owns(B,"parseInt"),false,path);
      for (const name of ["asIntN","asUintN"]) {
        assert.equal(owns(B,name),true,path);
        assert.equal(B[name].length,2,path);
      }
    }
    if (spec.kind === "hidden") {
      for (const o of [C,F.prototype,method]) assert.equal(Object.keys(o).length,0,path);
    }
    if (spec.kind === "write") assert.equal(ctx.x,P,path);
    else assert.equal(owns(ctx,"x"),false,path);
    if (instrument) {
      const expected = spec.kind === "write" ? ["write","same"]
        : spec.kind === "delete" ? ["verify","typeError","caught"] : ["test","assert"];
      assert.deepEqual(events,expected,path);
      assert.equal(probes.length,spec.probes,path);
      assert.equal(Reflect.set(C,"prototype",1),false,path);
      assert.equal(Reflect.deleteProperty(C,"prototype"),false,path);
      constant();
    }
  };
}

function monitor(ctx,row,mode,spec,source) {
  const guard = gates.get(spec.profile);
  guard.requireSource(row,spec,source);
  const finish = capture(ctx,row.path,spec,false);
  return result => {
    finish(result);
    guard.trace(row,mode,spec,source,other => capture(other,row.path,spec,true));
  };
}


export const scalarConstructor = makeObserver(select(cases,core),monitor);
export const scalarConstructorProbe = makeObserver(select(cases,probe),monitor);
export const scalarConstructorStrict = makeObserver(select(cases,strict),monitor);
