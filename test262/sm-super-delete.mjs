import assert from "node:assert/strict";
import { types } from "node:util";
import { Script } from "node:vm";
import { makeObserver } from "./try-flow.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";

const cases = new Map([
  ["test/staging/sm/class/superElemDelete.js",{"sha256":"b82d3f1ebd93312b39cbf00e38be4d984793175b5ac904c3bacc5639b63adc8e","kind":"element","probes":4,"profile":"smSuperDelete"}],
  ["test/staging/sm/class/superPropDelete.js",{"sha256":"494bbb78720aa833f6c852c319e325d4a207120117f981abf306647c0969ed54","kind":"property","probes":6,"profile":"smSuperDelete"}],
]);

export const smSuperDelete = makeObserver(cases,(ctx,{path},mode,spec) => {
  const named = spec.kind === "property";
  const root = ctx.Object.prototype, saved = root.toString;
  const checks = named ? [1,saved] : [0,0,0,0];
  const events = [];
  let changes = 0, observed = 0, detached, proxy;
  const caught = observeClassThrows(ctx,path,Array(spec.probes).fill(ctx.ReferenceError),fn => {
    assert.equal(Object.getPrototypeOf(fn),ctx.Function.prototype,path);
    assert.equal(Object.hasOwn(fn,"prototype"),false,path);
    assert.equal(fn.length,0,path);
    events.push("ref");
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,2,path);
      assert.ok(observed < checks.length,path);
      const expected = checks[observed++];
      assert.equal(args[0],expected,path);
      assert.equal(args[1],expected,path);
      events.push("same");
      return Reflect.apply(fn,self,args);
    }
  });
  ctx.Object.setPrototypeOf = new Proxy(ctx.Object.setPrototypeOf,{
    apply(fn,self,args) {
      assert.equal(self,ctx.Object,path);
      assert.equal(args.length,2,path);
      const [object,proto] = args, old = Object.getPrototypeOf(object);
      if (named && changes === 0) {
        assert.equal(object,ctx.thing2,path);
        assert.equal(old,root,path);
        assert.equal(types.isProxy(proto),true,path);
        proxy = proto;
        events.push("proxy");
      } else {
        assert.equal(changes,named ? 1 : 0,path);
        assert.equal(proto,null,path);
        assert.equal(old,Object.getPrototypeOf(Object.getPrototypeOf(ctx.d)),path);
        detached = object;
        events.push("null");
      }
      changes++;
      const out = Reflect.apply(fn,self,args);
      assert.equal(out,object,path);
      assert.equal(Object.getPrototypeOf(object),proto,path);
      return out;
    }
  });
  return result => {
    caught();
    assert.equal(observed,checks.length,path);
    assert.equal(changes,named ? 2 : 1,path);
    assert.deepEqual(events,named
      ? ["ref","ref","same","ref","same","proxy","ref","null","ref","ref"]
      : ["ref","same","ref","same","ref","same","null","ref","same"],path);
    assert.equal(Object.getPrototypeOf(result),root,path);
    assert.deepEqual(Reflect.ownKeys(result),[],path);
    assert.equal(root.toString,saved,path);
    const read = name => new Script(name).runInContext(ctx,{timeout:1000});
    const first = read("derived"), last = read(named ? "derivedTestDeleteProp" : "derivedTestDeleteElem");
    assert.equal(Object.getPrototypeOf(ctx.d),first.prototype,path);
    assert.equal(Object.getPrototypeOf(first),read("base"),path);
    assert.equal(last.prototype,detached,path);
    assert.equal(Object.getPrototypeOf(detached),null,path);
    assert.equal(Object.getPrototypeOf(last),read("base"),path);
    if (named) {
      assert.equal(read("saved"),saved,path);
      assert.equal(Object.getPrototypeOf(ctx.thing1),root,path);
      assert.equal(Object.getPrototypeOf(ctx.thing2),proxy,path);
    }
  };
});
