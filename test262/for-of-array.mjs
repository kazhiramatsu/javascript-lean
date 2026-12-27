import assert from "node:assert/strict";
import { Script } from "node:vm";

const cases = new Map([
  ["test/language/statements/for-of/Array.prototype.Symbol.iterator.js",{"sha256":"bc68107225957aa6e07eddd034e7fd96d09ddd9caf933e21e99e76d4a349f0c3","method":"iterator","probes":9}],
  ["test/language/statements/for-of/Array.prototype.entries.js",{"sha256":"78010243b30f8dbe1e914f45f34107470987077ce7d723e7a079e8fc5e313671","method":"entries","probes":25}],
  ["test/language/statements/for-of/Array.prototype.keys.js",{"sha256":"b3483fbd46d9ced0c3ce74dd25472a61e748cd89ac26e592eeb097e3827528e1","method":"keys","probes":9}],
  ["test/language/statements/for-of/array-key-get-error.js",{"sha256":"29846b5158921107ebd80df71eec39c7a6904bf3b27843288f11aad77f01d408","method":"throw","probes":2}],
  ["test/language/statements/for-of/array.js",{"sha256":"79a771f2739e8f33b488bffafe21c93c8ea5c5fc35e2a1077e3b7f4eca921160","method":"direct","probes":9}],
]);

export const observer = {
  paths: [...cases.keys()],
  get: path => cases.get(path),
  monitor: monitorForOfArray,
};

function inspect(ctx,src) {
  return new Script(src,{ filename:"for-of-inspection.js" }).runInContext(ctx,{ timeout:1000 });
}

function monitorForOfArray(ctx,row,mode,spec) {
  const { path } = row;
  assert.equal(cases.get(path),spec,path);
  assert.ok(mode === "strict" || mode === "sloppy",path);
  const { method,probes } = spec;
  const proto = inspect(ctx,"Array.prototype");
  const error = inspect(ctx,"Test262Error");
  const values = [0,"a",true,false,null,undefined,undefined,NaN];
  let array;
  let getter;
  let count = 0;
  const pairs = [];
  function frame() {
    if (!array) array = ctx.array;
    assert.equal(ctx.array,array,path);
    assert.equal(Object.getPrototypeOf(array),proto,path);
    if (method === "throw") {
      assert.equal(array.length,1,path);
      assert.equal(ctx.iterationCount,0,path);
      const desc = Object.getOwnPropertyDescriptor(array,"0");
      if (!getter) getter = desc.get;
      assert.equal(typeof getter,"function",path);
      assert.deepEqual(desc,{ get:getter,set:undefined,enumerable:false,configurable:false },path);
    } else {
      assert.equal(array.length,values.length,path);
      for (let i=0; i<values.length; i++) {
        const desc = Object.getOwnPropertyDescriptor(array,String(i));
        if (i === 5) assert.equal(desc,undefined,path);
        else assert.deepEqual(desc,{
          value:values[i],writable:true,enumerable:true,configurable:true
        },path);
      }
    }
  }
  for (const name of ["throws","sameValue"]) {
    ctx.assert[name] = new Proxy(ctx.assert[name],{
      apply(fn,receiver,args) {
        frame();
        assert.ok(count < probes,path);
        const result = Reflect.apply(fn,receiver,args);
        assert.equal(result,undefined,path);
        if (method === "throw") {
          if (count === 0) {
            assert.equal(name,"throws",path);
            assert.equal(args.length,2,path);
            assert.equal(args[0],error,path);
            assert.equal(typeof args[1],"function",path);
          } else {
            assert.equal(name,"sameValue",path);
            assert.deepEqual(Array.from(args),[0,0,"The loop body is not evaluated"],path);
          }
          frame();
        } else {
          assert.equal(name,"sameValue",path);
          const entries = method === "entries";
          const i = entries ? Math.floor(count/3) : count;
          assert.equal(ctx.i,i,path);
          if (i === values.length) {
            assert.deepEqual(Array.from(args),[i,i,"Visits all elements"],path);
          } else {
            let msg = "element at index " + i;
            let expected = method === "keys" ? i : values[i];
            if (entries) {
              const j = count % 3;
              if (j === 0) {
                assert.ok(!pairs.includes(ctx.value),path);
                pairs.push(ctx.value);
              }
              assert.equal(ctx.value,pairs[i],path);
              assert.equal(Object.getPrototypeOf(ctx.value),proto,path);
              assert.deepEqual(Array.from(ctx.value),[i,values[i]],path);
              expected = [i,values[i],2][j];
              msg += ": value (array " + ["key","value","length"][j] + ")";
            } else assert.ok(Object.is(ctx.value,expected),path);
            assert.deepEqual(Array.from(args),[expected,expected,msg],path);
          }
        }
        count++;
        return result;
      }
    });
  }
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(count,probes,path);
    frame();
    if (method !== "throw") assert.equal(ctx.i,values.length,path);
  };
}
