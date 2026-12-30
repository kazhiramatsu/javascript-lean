import assert from "node:assert/strict";
import { makeObserver, noFailure, bindings } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/reserved-words/ident-name-global-property-accessor.js",{"sha256":"bd72f35618571e1f45e3c30d9a5b60d2dd3f775b0eac8c4861ca1dcbaa0b0d86","kind":"accessor","probes":9,"profile":"identifierProps","names":["undefined","NaN","Infinity"],"order":["undefined","NaN","Infinity"]}],
  ["test/language/reserved-words/ident-name-global-property-memberexpr-str.js",{"sha256":"780b0141e591d6ca0a5d7bfbd5e7f757aad78333a98de244953708e5af74a76d","kind":"bracket","probes":6,"profile":"identifierProps","names":["undefined","NaN","Infinity"],"order":["undefined","NaN","Infinity"]}],
  ["test/language/reserved-words/ident-name-global-property-memberexpr.js",{"sha256":"9802f1462321b063c683619ebad883047f43598afc971a655b271bdd61263ad9","kind":"dot","probes":6,"profile":"identifierProps","names":["undefined","NaN","Infinity"],"order":["undefined","NaN","Infinity"]}],
  ["test/language/reserved-words/ident-name-global-property-prop-name.js",{"sha256":"9985074711644b9588e42edd75af1fe75a89f6f8ba37d0b454f07acf63214416","kind":"fields","probes":6,"profile":"identifierProps","names":["undefined","NaN","Infinity"],"order":["undefined","NaN","Infinity"]}],
  ["test/language/reserved-words/ident-name-keyword-accessor.js",{"sha256":"6345bcac12be0ffca356c81a56be7bc3ae01b2e2f4c904b969cdcf1550e91d8c","kind":"accessor","probes":129,"profile":"identifierProps","names":["await","break","case","catch","class","const","continue","debugger","default","delete","do","else","export","extends","finally","for","function","if","import","in","instanceof","new","return","super","switch","this","throw","try","typeof","var","void","while","with","yield","enum","implements","interface","package","private","protected","public","let","static"],"order":["await","break","case","catch","class","const","continue","debugger","default","delete","do","else","export","extends","finally","for","function","if","import","in","instanceof","new","return","super","switch","this","throw","try","typeof","var","void","while","with","yield","enum","implements","interface","package","protected","private","public","let","static"]}],
  ["test/language/reserved-words/ident-name-keyword-memberexpr-str.js",{"sha256":"cfe298b93d6b47adf6dad67f8eb36b8b30425fcf5cfd1fda8f4f21899d0e4e83","kind":"bracket","probes":86,"profile":"identifierProps","names":["await","break","case","catch","class","const","continue","debugger","default","delete","do","else","export","extends","finally","for","function","if","import","in","instanceof","new","return","super","switch","this","throw","try","typeof","var","void","while","with","yield","enum","implements","interface","package","protected","private","public","let","static"],"order":["await","break","case","catch","class","const","continue","debugger","default","delete","do","else","export","extends","finally","for","function","if","import","in","instanceof","new","return","super","switch","this","throw","try","typeof","var","void","while","with","yield","enum","implements","interface","package","protected","private","public","let","static"]}],
  ["test/language/reserved-words/ident-name-keyword-memberexpr.js",{"sha256":"77d2ed23cfcf32d2535195a19e70e4829c1f3f16cca7991110739b17a832e55a","kind":"dot","probes":86,"profile":"identifierProps","names":["await","break","case","catch","class","const","continue","debugger","default","delete","do","else","export","extends","finally","for","function","if","import","in","instanceof","new","return","super","switch","this","throw","try","typeof","var","void","while","with","yield","enum","implements","interface","package","protected","private","public","let","static"],"order":["await","break","case","catch","class","const","continue","debugger","default","delete","do","else","export","extends","finally","for","function","if","import","in","instanceof","new","return","super","switch","this","throw","try","typeof","var","void","while","with","yield","enum","implements","interface","package","protected","private","public","let","static"]}],
  ["test/language/reserved-words/ident-name-keyword-prop-name.js",{"sha256":"1aad0ba24d920942b9f927ce203e10ab5a46359dedccd119f3be7132a74b6cc0","kind":"fields","probes":86,"profile":"identifierProps","names":["await","break","case","catch","class","const","continue","debugger","default","delete","do","else","export","extends","finally","for","function","if","import","in","instanceof","new","return","super","switch","this","throw","try","typeof","var","void","while","with","yield","enum","implements","interface","package","protected","private","public","let","static"],"order":["await","break","case","catch","class","const","continue","debugger","default","delete","do","else","export","extends","finally","for","function","if","import","in","instanceof","new","return","super","switch","this","throw","try","typeof","var","void","while","with","yield","enum","implements","interface","package","protected","private","public","let","static"]}],
  ["test/language/reserved-words/ident-name-reserved-word-literal-accessor.js",{"sha256":"bce3d540baf29e72796ad443d38bb8717fc9963340bb8294ad9406575d2693bb","kind":"accessor","probes":9,"profile":"identifierProps","names":["null","true","false"],"order":["null","true","false"]}],
  ["test/language/reserved-words/ident-name-reserved-word-literal-memberexpr-str.js",{"sha256":"7f011b6fa35f11c1d11bd07e88fa6927a25d40454da6471584a679980f43a6bd","kind":"bracket","probes":6,"profile":"identifierProps","names":["null","true","false"],"order":["null","true","false"]}],
  ["test/language/reserved-words/ident-name-reserved-word-literal-memberexpr.js",{"sha256":"dc2332afc26cc2f078e6bdfb847871f247bb6f56a97a9dbd1d6a694ed233cb96","kind":"dot","probes":6,"profile":"identifierProps","names":["null","true","false"],"order":["null","true","false"]}],
  ["test/language/reserved-words/ident-name-reserved-word-literal-prop-name.js",{"sha256":"e7878540e7da4b570b964bdf2be975fe154660afefca5539984ff032d41fa81c","kind":"fields","probes":6,"profile":"identifierProps","names":["null","true","false"],"order":["null","true","false"]}],
]);

// Retain the original receiver and methods. Proxies on the instrumented
// run record each invocation between the first and last assertions.
function monitor(ctx,row,mode,spec) {
  const { path } = row;
  const { names,order } = spec;
  const pair = spec.kind === "accessor";
  const globals = ["test","tokenCodes","arr","i","propertyName"];
  for (const name of globals) assert.equal(name in ctx,false,path);
  const proto = ctx.Object.prototype;
  const fn = ctx.Function.prototype;
  const own = proto.hasOwnProperty;
  const get = Object.getOwnPropertyDescriptor;
  const define = Object.defineProperty;
  const noError = noFailure(ctx,path);
  const events = [];
  let count = 0,table;
  const wrapped = new Map();
  const unique = new Set();

  proto.hasOwnProperty = new Proxy(own,{
    apply(target,self,args) {
      if (!table && self === ctx.tokenCodes) table = self;
      if (!table || self !== table) return Reflect.apply(target,self,args);
      const x = order[ctx.i];
      assert.equal(typeof x,"string",path);
      assert.equal(ctx.propertyName,x,path);
      assert.deepEqual([...args],[x],path);
      const hit = Reflect.apply(target,self,args);
      assert.equal(hit,true,path);
      events.push(["has",x]);
      if (pair) {
        const d = get(table,x);
        assert.equal(d.enumerable,true,path);
        assert.equal(d.configurable,true,path);
        const updates = { ...d };
        for (const side of ["get","set"]) {
          const original = d[side];
          assert.equal(Object.getPrototypeOf(original),fn,path);
          assert.equal(original.name,side+" "+x,path);
          assert.equal(original.length,Number(side==="set"),path);
          assert.equal(unique.has(original),false,path);
          unique.add(original);
          updates[side] = new Proxy(original,{
            apply(call,receiver,values) {
              assert.equal(receiver,table,path);
              assert.deepEqual([...values],side==="get"?[]:[0],path);
              assert.equal(ctx.test,order[ctx.i-1],path);
              const result = Reflect.apply(call,receiver,values);
              assert.equal(result,side==="get"?x:undefined,path);
              assert.equal(ctx.test,side==="set"?x:order[ctx.i-1],path);
              events.push([side,x]);
              return result;
            }
          });
        }
        wrapped.set(x,{d,updates});
        define(table,x,updates);
      }
      return hit;
    }
  });

  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(target,self,args) {
      const x = order[ctx.i];
      const which = events.at(-1)?.[0] === "set" ? "sets" : "has";
      assert.deepEqual([...args],[x,x,'Property "'+x+'" '+which+' correct value'],path);
      const value = Reflect.apply(target,self,args);
      assert.equal(value,undefined,path);
      events.push([which+"Value",x]); ++count;
      return value;
    }
  });
  ctx.assert = new Proxy(ctx.assert,{
    apply(target,self,args) {
      const x = order[ctx.i];
      assert.deepEqual([...args],[true,'Property "'+x+'" found'],path);
      const value = Reflect.apply(target,self,args);
      assert.equal(value,undefined,path);
      events.push(["own",x]); ++count;
      return value;
    }
  });
  return output => {
    assert.equal(output,undefined,path);
    noError();
    assert.equal(count,spec.probes,path);
    const stages = pair ? ["has","own","get","hasValue","set","setsValue"] : ["has","own","hasValue"];
    assert.deepEqual(events,order.flatMap(x=>stages.map(step=>[step,x])),path);
    assert.equal(Object.getPrototypeOf(table),proto,path);
    assert.deepEqual(Reflect.ownKeys(table),names,path);
    assert.equal(Object.getPrototypeOf(ctx.arr),ctx.Array.prototype,path);
    assert.deepEqual([...ctx.arr],order,path);
    const expected = new Map([["tokenCodes",table],["arr",ctx.arr],
      ["i",order.length],["propertyName",order.at(-1)]]);
    if (pair) expected.set("test",order.at(-1));
    bindings(ctx,path,globals,expected);
    for (const x of names) {
      if (pair) {
        const {d,updates} = wrapped.get(x);
        assert.deepEqual(get(table,x),updates,path);
        define(table,x,d);
        assert.deepEqual(get(table,x),d,path);
      } else {
        assert.deepEqual(get(table,x),{value:x,writable:true,enumerable:true,configurable:true},path);
      }
    }
    proto.hasOwnProperty = own;
  };
}
export const identifierProps = makeObserver(cases,monitor);
