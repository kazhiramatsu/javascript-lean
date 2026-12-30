import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/directive-prologue/10.1.1-1-s.js",{"sha256":"b8541cb24e8650faa39be73d33867efc35b61fa390bd33178763439584bc820b","kind":"locals","probes":1,"profile":"directive","both":false}],
  ["test/language/directive-prologue/10.1.1-10-s.js",{"sha256":"207ab657a32bd43963315d50f6b2d908710780d401f1046ab459164ae0645d1f","kind":"locals","probes":1,"profile":"directive","both":false}],
  ["test/language/directive-prologue/10.1.1-3-s.js",{"sha256":"9e3016d8ab00df2c3d8febfad079fd8e63deae806bd2c2091603f459a351d4c3","kind":"locals","probes":1,"profile":"directive","both":false}],
  ["test/language/directive-prologue/10.1.1-4-s.js",{"sha256":"fa8335b4206a4b5df94a9a618c91e0081621c0232daf46f946a42e8e009ec5a4","kind":"locals","probes":1,"profile":"directive","both":false}],
  ["test/language/directive-prologue/10.1.1-6-s.js",{"sha256":"3032890eb52b5e460233d6bcc3315bcc52fea4f52090cd1bbf11e4ddf2246df8","kind":"locals","probes":2,"profile":"directive","both":true}],
  ["test/language/directive-prologue/10.1.1-7-s.js",{"sha256":"05b1fd264407934594873906831075eaded70b8656c3e4fae0c13f93bb19ce01","kind":"locals","probes":1,"profile":"directive","both":false}],
  ["test/language/directive-prologue/10.1.1-9-s.js",{"sha256":"aec7e193f6fa235a6172b19c416ecdd31b9a32f6c24acce2d3b92531d2670563","kind":"locals","probes":1,"profile":"directive","both":false}],
  ["test/language/directive-prologue/14.1-1-s.js",{"sha256":"b5d261f2038946bc0f569df557d281efdad43c9f772a3014ae3ae10d6e83b970","kind":"receiver","probes":1,"profile":"directive","same":true}],
  ["test/language/directive-prologue/14.1-10-s.js",{"sha256":"ed94a858192c4f41ec2c5548a05cd847c015d2cced8d4c49f06be306c84794d1","kind":"receiver","probes":1,"profile":"directive","same":true}],
  ["test/language/directive-prologue/14.1-11-s.js",{"sha256":"e7de88e1a117666e7bea1cf2cecbbd35f26f4a0ef79fdadd8bae6250fa056815","kind":"receiver","probes":1,"profile":"directive","same":true}],
  ["test/language/directive-prologue/14.1-12-s.js",{"sha256":"0a9d393c5806852d4ce1c0690bb82ce99b7abca07dcc669b9daad246bbe49020","kind":"receiver","probes":1,"profile":"directive","same":true}],
  ["test/language/directive-prologue/14.1-13-s.js",{"sha256":"afe641c0f6305b1d585de99a34de93096e2ee25ec61d44cf13519cc636ed22d2","kind":"receiver","probes":1,"profile":"directive","same":true}],
  ["test/language/directive-prologue/14.1-14-s.js",{"sha256":"075af4364f6f96078b19418e6cbeedc51ef2327862603a926170d10ee12f216b","kind":"receiver","probes":1,"profile":"directive","same":true}],
  ["test/language/directive-prologue/14.1-15-s.js",{"sha256":"0eb8b8f96039625affbeaef0a3b109f4ce3fa81093b3f3cc4605f60eab63aab5","kind":"receiver","probes":1,"profile":"directive","same":true}],
  ["test/language/directive-prologue/14.1-16-s.js",{"sha256":"a96c94014f43eb4bd52ac0e199859d786ab050060213d99c06f5568d91731c3e","kind":"receiver","probes":1,"profile":"directive","same":false}],
  ["test/language/directive-prologue/14.1-17-s.js",{"sha256":"c0ccfe8b8271563e824d3f098afbc5f70558747eaadf1d3fb4e280f8d02611bd","kind":"receiver","probes":1,"profile":"directive","same":false}],
  ["test/language/directive-prologue/14.1-2-s.js",{"sha256":"37626b61a4af5e09ebc09484efc66901f3cc4b54bc56081fdf423d66ecc5d979","kind":"receiver","probes":1,"profile":"directive","same":true}],
  ["test/language/directive-prologue/14.1-3-s.js",{"sha256":"1bb541f59158b997e398f6e480ddf9825ff46ff0cc125f04a5a203bc1c4ff083","kind":"receiver","probes":1,"profile":"directive","same":false}],
  ["test/language/directive-prologue/14.1-4-s.js",{"sha256":"767f2553a8e231318de84fdb5ebfda62aa76669ee83156f036d7c6445c2eeafd","kind":"receiver","probes":1,"profile":"directive","same":false}],
  ["test/language/directive-prologue/14.1-5-s.js",{"sha256":"d8ad6a6ff0873f117f4ee68e447275166c762dda398ad26e56fb8853dd2922da","kind":"receiver","probes":1,"profile":"directive","same":false}],
  ["test/language/directive-prologue/14.1-6-s.js",{"sha256":"01f1bd48cab470efaf33ad7f565bb2e41202ea1fd818ba2beb9580d0e3ded7b3","kind":"receiver","probes":1,"profile":"directive","same":false}],
  ["test/language/directive-prologue/14.1-7-s.js",{"sha256":"1d1753af0ce7b7f146c1f776ec7ca9ecb51a062ba3a6148019e0fc3cdc578df6","kind":"receiver","probes":1,"profile":"directive","same":false}],
  ["test/language/directive-prologue/14.1-8-s.js",{"sha256":"3d862cfb1ecefab28e7f16fc85ae93e6640687bd89e5b7568c11d268c40e823d","kind":"receiver","probes":1,"profile":"directive","same":true}],
  ["test/language/directive-prologue/14.1-9-s.js",{"sha256":"4a443cabcc5ef726d1611390e74475389e9628cf3ba454108927ab9aca6d001b","kind":"receiver","probes":1,"profile":"directive","same":true}],
]);


function monitor(ctx,row,mode,spec) {
  const {path} = row;
  assert.equal(mode,"sloppy",path);
  assert.deepEqual(row.flags,["noStrict"],path);
  const noThrow = noFailure(ctx,path);
  const calls = [];
  const proto = ctx.Function.prototype;
  const fn = spec.kind === "receiver" ? "foo" : "testcase";
  const other = fn === "foo" ? "testcase" : "foo";
  for (const name of ["public","interface","x",fn,other]) assert.equal(name in ctx,false,path);
  let checks;
  if (spec.kind === "receiver") {
    proto.call = new Proxy(proto.call,{
      apply(target,receiver,args) {
        if (receiver !== ctx.foo) return Reflect.apply(target,receiver,args);
        assert.equal(args.length,1,path);
        assert.equal(args[0],undefined,path);
        const out = Reflect.apply(target,receiver,args);
        assert.equal(out,true,path);
        calls.push("returned");
        return out;
      },
    });
    ctx.assert = new Proxy(ctx.assert,{
      apply(target,receiver,args) {
        assert.equal(args.length,1,path);
        assert.equal(args[0],true,path);
        calls.push("asserted");
        return Reflect.apply(target,receiver,args);
      },
    });
    checks = () => assert.deepEqual(calls,["returned","asserted"],path);
  } else {
    checks = sameChecks(ctx,path,spec.both ? [[1,1,"public"],[2,2,"interface"]] : [[1,1]]);
  }
  return output => {
    assert.equal(output,undefined,path);
    noThrow();
    checks();
    for (const name of ["public","interface","x",other]) assert.equal(name in ctx,false,path);
    const desc = Object.getOwnPropertyDescriptor(ctx,fn);
    assert.ok(desc && desc.writable && desc.enumerable && !desc.configurable,path);
    assert.equal(Object.getPrototypeOf(desc.value),proto,path);
    assert.equal(desc.value.name,fn,path);
    assert.equal(desc.value.length,0,path);
    if (spec.kind === "receiver") {
      const control = new Script("Reflect.apply(foo, {}, [])");
      assert.equal(control.runInContext(ctx,{timeout:1000}),!spec.same,path);
    }
  };
}

export const directive = makeObserver(cases,monitor);
