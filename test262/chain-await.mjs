import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { types } from "node:util";
import { Script } from "node:vm";

const entries = new Map([
  ["test/language/expressions/optional-chaining/member-expression-async-literal.js",["b76dead7c6191f4c27bc7fb74b8b51b4d688def96b817d391cae109c8aba39dd","string",2]],
  ["test/language/expressions/optional-chaining/member-expression-async-this.js",["e174f2f410bf24dea61149e973fc9739a766a34790a840e0999728782416d26f","receiver",1]],
  ["test/language/expressions/optional-chaining/optional-chain-async-optional-chain-square-brackets.js",["f8e1994dc1994a9574c5341d6c2a9382703d49ba8e3262baa1cd1a241e352b5b","nested",4]],
  ["test/language/expressions/optional-chaining/optional-chain-async-square-brackets.js",["4671c9d7943e8e2cc4d28347da6ca1b3143278eeab7c4d08c7aa2b08700359f4","arrays",4]],
]);

export function chainAwaitMetadata(row,profile,source) {
  const {path} = row;
  assert.ok(entries.has(path),path);
  const [digest,kind,probes] = entries.get(path);
  const helper = kind !== "receiver";
  assert.equal(profile,helper ? "asyncChainAwait" : "asyncChainReturn",path);
  assert.equal(row.sha256,digest,path);
  if (source !== undefined) assert.equal(createHash("sha256").update(source).digest("hex"),digest,path);
  const includes = helper ? ["asyncHelpers.js"] : [];
  assert.deepEqual([row.phase,row.type,row.flags,row.includes,row.modes,row.harness],
    ["positive",null,["async"],includes,["sloppy","strict"],
      ["assert.js","sta.js","doneprintHandle.js",...includes]],path);
  return { kind, helper, probes };
}

export function monitorChainAwait(ctx,path,spec) {
  const {kind,helper,probes} = spec;
  assert.equal(entries.get(path)?.[1],kind,path);
  assert.equal(helper,kind !== "receiver",path);
  assert.equal(entries.get(path)[2],probes,path);
  const PromiseCtor = new Script("Promise").runInContext(ctx,{timeout:1000});
  const proto = PromiseCtor.prototype;
  const events = [];
  const watch = (obj,name) => {
    const fn = obj[name];
    assert.equal(typeof fn,"function",path);
    obj[name] = new Proxy(fn,{
      apply(original,receiver,args) {
        const slot = { name,receiver,args };
        events.push(slot);
        slot.result = Reflect.apply(original,receiver,args);
        slot.ok = true;
        return slot.result;
      }
    });
  };
  if (helper) watch(ctx,"asyncTest");
  watch(ctx.assert,"sameValue");
  watch(ctx,"$DONE");
  watch(PromiseCtor,"resolve");
  watch(PromiseCtor,"reject");
  return result => {
    const promise = value => {
      assert.ok(types.isPromise(value),path);
      assert.equal(Object.getPrototypeOf(value),proto,path);
    };
    if (helper) assert.equal(result,undefined,path);
    else promise(result);
    const same = v => ["sameValue",v,v];
    const expected = {
      receiver: [["resolve",33],same(33),["$DONE",undefined]],
      string: [same("h"),same(undefined)],
      nested: [same(11),["resolve",1],same(33),["resolve",[44,55]],same(55),same(undefined)],
      arrays: [same(11),["resolve",1],same(33),["resolve",55],same(55),same(undefined)]
    }[kind];
    if (helper) {
      assert.equal(typeof ctx.checkAssertions,"function",path);
      expected.unshift(["asyncTest",ctx.checkAssertions]);
      expected.push(["$DONE"]);
    }
    assert.equal(events.length,expected.length,path);
    expected.forEach(([name,...args],i) => {
      const ev = events[i];
      assert.equal(ev.name,name,path);
      assert.equal(ev.ok,true,path);
      assert.equal(ev.args.length,args.length,path);
      args.forEach((v,j) => {
        const got = ev.args[j];
        if (Array.isArray(v)) {
          assert.ok(Array.isArray(got),path);
          assert.equal(got.length,v.length,path);
          v.forEach((n,k) => assert.equal(got[k],n,path));
        } else assert.equal(got,v,path);
      });
      if (name === "resolve") {
        assert.equal(ev.receiver,PromiseCtor,path);
        promise(ev.result);
      } else assert.equal(ev.result,undefined,path);
    });
  };
}
