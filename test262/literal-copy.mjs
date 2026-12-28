import assert from "node:assert/strict";
import { Script } from "node:vm";
import { expectData } from "./annex-eval-common.mjs";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/expressions/object/dstr/object-rest-proxy-get-not-called-on-dontenum-keys.js",{"sha256":"050f6a25e4f3536ef955fbae1595aa691f5f0f208b3df5ac116ab39295c85cf3","profile":"literalCopyProperty","kind":"restEnumerable","probes":5}],
  ["test/language/expressions/object/dstr/object-rest-proxy-gopd-not-called-on-excluded-keys.js",{"sha256":"3b16a1b8d456294425703148fcf8add1021859ede476eb7676f46c1cec5b4597","profile":"literalCopy","kind":"restExcluded","probes":1}],
  ["test/language/expressions/object/dstr/object-rest-proxy-ownkeys-returned-keys-order.js",{"sha256":"4c6ede9430244d68cc6774602a17e11c65040e83da341c78d2a9f1f6af57773d","profile":"literalCopy","kind":"restOrder","probes":1}],
  ["test/language/expressions/object/object-spread-proxy-get-not-called-on-dontenum-keys.js",{"sha256":"689606be3f34321eb9b3e63c5e077b6aee0fbe5db2480a46fe63e1eb190ae482","profile":"literalCopyProperty","kind":"spreadEnumerable","probes":5}],
  ["test/language/expressions/object/object-spread-proxy-no-excluded-keys.js",{"sha256":"fce2499467f5478f86f9490b3e953ab36dd800fe9cc73dab8e1aa5d04a4c3a64","profile":"literalCopy","kind":"spreadEmpty","probes":1}],
  ["test/language/expressions/object/object-spread-proxy-ownkeys-returned-keys-order.js",{"sha256":"6f51d41d2bdd8c943a522035f92630b152d1aad72ea19dda089c0062e5db013b","profile":"literalCopy","kind":"spreadOrder","probes":1}],
]);

function install(ctx,row,mode,spec) {
  const { path } = row;
  const O = ctx.Object.prototype;
  const seen = [];
  const complete = spec.profile==="literalCopyProperty";
  assert.equal(row.includes.includes("propertyHelper.js"),complete,path);
  function checkArray(a,expected) {
    assert.equal(Array.isArray(a),true,path);
    assert.equal(a.length,expected.length,path);
    for (let j=0;j<expected.length;j++) {
      assert.equal(Object.hasOwn(a,j),true,path);
      assert.equal(a[j],expected[j],path);
    }
  }
  function layout() {
    if (complete) {
      const hidden = [ctx.dontEnumSymbol,"dontEnumString","0"];
      const visible = [ctx.enumerableSymbol,"enumerableString","1"];
      assert.equal(typeof hidden[0],"symbol",path);
      assert.equal(typeof visible[0],"symbol",path);
      assert.notEqual(hidden[0],visible[0],path);
      checkArray(ctx.dontEnumKeys,hidden);
      checkArray(ctx.enumerableKeys,visible);
      return {all:[...hidden,...visible],visible};
    }
    if (spec.kind==="restExcluded") {
      const excluded = [ctx.excludedSymbol,"excludedString","0"];
      const included = [ctx.includedSymbol,"includedString","1"];
      assert.equal(typeof excluded[0],"symbol",path);
      assert.equal(typeof included[0],"symbol",path);
      assert.notEqual(excluded[0],included[0],path);
      checkArray(ctx.excludedKeys,excluded);
      checkArray(ctx.includedKeys,included);
      return {all:[...excluded,...included],included};
    }
    const s = spec.kind==="spreadEmpty" ? ctx.sym : ctx.ownKeysResult[0];
    assert.equal(typeof s,"symbol",path);
    return {all:[s,"foo","0"]};
  }
  function plain(obj,expected) {
    assert.equal(Object.getPrototypeOf(obj),O,path);
    checkArray(Reflect.ownKeys(obj),expected);
  }
  ctx.assert.compareArray = new Proxy(ctx.assert.compareArray,{
    apply(fn,self,args) {
      const {all,included,visible} = layout();
      const first = seen.length === 0;
      assert.ok(first || (complete && seen.length===1),path);
      assert.equal(args.length,2,path);
      const values = first ? (included ?? all) : visible;
      assert.equal(args[0],first ? ctx.getOwnKeys : ctx.getKeys,path);
      assert.equal(args[1],first ? (included ? ctx.includedKeys : ctx.ownKeysResult) : ctx.enumerableKeys,path);
      assert.notEqual(args[0],args[1],path);
      checkArray(args[0],values);
      checkArray(args[1],values);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,undefined,path);
      seen.push("compare");
      return result;
    }
  });
  const output = () => spec.kind==="restEnumerable" ? ctx.rest : ctx.result;
  if (complete) {
    ctx.verifyProperty = new Proxy(ctx.verifyProperty,{
      apply(fn,self,args) {
        const {visible} = layout();
        const i = seen.length - 2;
        assert.ok(i>=0 && i<3,path);
        const owner = output(), k = visible[i];
        assert.equal(args.length,3,path);
        assert.equal(args[0],owner,path);
        assert.equal(args[1],k,path);
        if (i===0) plain(owner,["1","enumerableString",ctx.enumerableSymbol]);
        assert.equal(ctx.VALUE_GET,"VALUE_GET",path);
        assert.equal(ctx.VALUE_GOPD,"VALUE_GOPD",path);
        if (spec.kind==="spreadEnumerable") assert.equal(ctx.VALUE_LITERAL,"VALUE_LITERAL",path);
        expectData(path,owner,k,ctx.VALUE_GET,true,true,true);
        plain(args[2],["value","writable","enumerable","configurable"]);
        for (const field of ["value","writable","enumerable","configurable"]) {
          expectData(path,args[2],field,field==="value" ? ctx.VALUE_GET : true,true,true,true);
        }
        const result = Reflect.apply(fn,self,args);
        assert.equal(result,true,path);
        assert.equal(Object.hasOwn(owner,k),false,path);
        seen.push("verify");
        return result;
      }
    });
  }
  return completion => {
    assert.equal(completion,complete ? true : undefined,path);
    assert.equal(seen.length,spec.probes,path);
    const {all,included,visible} = layout();
    checkArray(ctx.ownKeysResult,all);
    checkArray(ctx.getOwnKeys,included ?? all);
    if (complete) {
      checkArray(ctx.getKeys,visible);
      plain(output(),[]);
    }
    if (spec.kind==="restExcluded") {
      plain(ctx.rest,[]);
      for (const k of ["_","excludedString","excludedIndex"]) {
        assert.equal(Object.hasOwn(ctx,k),true,path);
        assert.equal(ctx[k],undefined,path);
      }
    }
    if (spec.kind==="restOrder") {
      const obj = new Script("$").runInContext(ctx,{timeout:1000});
      plain(obj,[]);
    }
  };
}

function profile(name) {
  return makeObserver(new Map([...cases].filter(([,entry]) => entry.profile === name)),install);
}
export const literalCopy = profile("literalCopy");
export const literalCopyProperty = profile("literalCopyProperty");
