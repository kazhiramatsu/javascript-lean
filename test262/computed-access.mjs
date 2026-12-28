import assert from "node:assert/strict";
import { Script } from "node:vm";
import { expectData } from "./annex-eval-common.mjs";
import { makeObserver,noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/computed-property-names/class/accessor/getter-duplicates.js",{sha256:"479f2316505c301aca80b80aa176c5b19ec535e08be94e699cdb9bb34390cd5f",profile:"computedAccess",kind:"classGetterDuplicates",probes:4}],
  ["test/language/computed-property-names/class/accessor/getter.js",{sha256:"cfe5bcc6f9a895ab7ca9a58a9bb767158cce4643fe546d6db04b5471e37d81d0",profile:"computedAccess",kind:"classGetter",probes:1}],
  ["test/language/computed-property-names/class/accessor/setter-duplicates.js",{sha256:"5afe90fb0d08d9815c590c03d7599949d012d402cb99d11f3fd14fe7359286d5",profile:"computedAccess",kind:"classSetterDuplicates",probes:4}],
  ["test/language/computed-property-names/class/accessor/setter.js",{sha256:"91a1e4eae60b27cc0c16948879b657cf0c4dee9b418b20a5fd8cda09bb231233",profile:"computedAccess",kind:"classSetter",probes:1}],
  ["test/language/computed-property-names/object/accessor/getter-duplicates.js",{sha256:"8d1cc606146e721aa176ae34ff3e79fd7f2b2f6aa6702f4691e0d581594c6e1d",profile:"computedAccess",kind:"objectGetterDuplicates",probes:4}],
  ["test/language/computed-property-names/object/accessor/getter.js",{sha256:"d6a5bbdd99eba862eae43da6b9101c40c61de12a90730e46d2ea939413df58bd",profile:"computedAccess",kind:"objectGetter",probes:3}],
  ["test/language/computed-property-names/object/accessor/setter-duplicates.js",{sha256:"506382dbcededef930be8bc313dedb79841a962552aed4eceb483fdf3becee69",profile:"computedAccess",kind:"objectSetterDuplicates",probes:4}],
  ["test/language/computed-property-names/object/accessor/setter.js",{sha256:"eb16a6d8de1eebf81803671fac6a0464a3cca3ef6c0700ee272fb3ca251e642b",profile:"computedAccess",kind:"objectSetter",probes:1}],
]);

function install(ctx,row,mode,{kind,probes}) {
  const {path} = row;
  const clean = noFailure(ctx,path);
  const fnProto = ctx.Function.prototype;
  const objProto = ctx.Object.prototype;
  const instance = kind.startsWith("class");
  const setter = kind.includes("Setter");
  const duplicates = kind.endsWith("Duplicates");
  const symbol = !instance && !duplicates;
  const hits = [];
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      assert.equal(args.length,3,path);
      assert.equal(typeof args[2],"string",path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,undefined,path);
      hits.push({value:args[0],expected:args[1],count:ctx.calls,s:ctx.s});
      return result;
    }
  });
  return result => {
    clean();
    assert.equal(result,undefined,path);
    assert.equal(hits.length,probes,path);
    if (symbol) {
      assert.equal(typeof ctx.s,"symbol",path);
      expectData(path,ctx,"s",ctx.s,true,true,false);
    }
    const count = symbol ? 3 : 1;
    if (setter) expectData(path,ctx,"calls",count,true,true,false);
    for (const [i,hit] of hits.entries()) {
      const wanted = setter ? count : symbol ? ["A",1,ctx.s][i] : "ABCD"[i];
      assert.equal(hit.value,wanted,path);
      assert.equal(hit.expected,wanted,path);
      if (symbol) assert.equal(hit.s,ctx.s,path);
      if (setter) assert.equal(hit.count,count,path);
    }
    const seen = new Set();
    const names = instance ? ["C","C2","C3","C4"] : ["A","B","C","D"];
    for (const [i,name] of names.slice(0,duplicates ? 4 : 1).entries()) {
      const binding = instance ? new Script(name).runInContext(ctx,{timeout:1000}) : ctx[name];
      const o = instance ? binding.prototype : binding;
      assert.equal(Object.getPrototypeOf(o),objProto,path);
      if (instance) {
        expectData(path,binding,"prototype",o,false,false,false);
        expectData(path,o,"constructor",binding,true,false,true);
      } else expectData(path,ctx,name,o,true,true,false);
      const keys = symbol ? ["1","a",ctx.s] : ["abcd"[i]];
      const own = Reflect.ownKeys(o);
      assert.equal(own.length,keys.length+Number(instance),path);
      for (const [j,key] of keys.entries()) {
        assert.equal(own[j+Number(instance)],key,path);
        const d = Object.getOwnPropertyDescriptor(o,key);
        assert.equal("value" in d,false,path);
        assert.equal(d.enumerable,!instance,path);
        assert.equal(d.configurable,true,path);
        assert.equal(setter ? d.get : d.set,undefined,path);
        const active = setter ? d.set : d.get;
        assert.equal(typeof active,"function",path);
        assert.equal(Object.getPrototypeOf(active),fnProto,path);
        assert.equal(active.length,Number(setter),path);
        assert.equal(seen.has(active),false,path);
        seen.add(active);
      }
    }
  };
}

export const computedAccess = makeObserver(cases,install);
