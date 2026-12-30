import assert from "node:assert/strict";
import { instrument, makeObserver, sameChecks } from "./try-flow.mjs";
import { encodedUnits, decodedUnits } from "./annex-escape.mjs";

const cases = new Map([
  ["test/annexB/built-ins/escape/argument_bigint.js",{"sha256":"c491fa8d51121a8658e4ade11dea39366d56cd74149533b6c9b1f918157f3a18","kind":"escape","probes":2,"profile":"annexEscapeScalar","big":true}],
  ["test/annexB/built-ins/escape/argument_types.js",{"sha256":"1554c433ecd80596be91a1bf2ede95605787d62351d2d154c7d3ed2a531ecb4e","kind":"escape","probes":11,"profile":"annexEscapeScalar","big":false}],
  ["test/annexB/built-ins/unescape/argument_bigint.js",{"sha256":"b070aececf3ea1f2ea640062e24410eb7c779e17a2a6a36547c386f736d037a1","kind":"unescape","probes":2,"profile":"annexEscapeScalar","big":true}],
  ["test/annexB/built-ins/unescape/argument_types.js",{"sha256":"51da8c571eeb6388ae2982dc93b535d1e0a1ab89e560d2744a80c0cc528954c4","kind":"unescape","probes":11,"profile":"annexEscapeScalar","big":false}],
]);


const scalars=[
  [[null],"null"],[[undefined],"undefined"],[[],"undefined"],
  [[true],"true"],[[false],"false"],[[-0],"0"],[[0],"0"],[[1],"1"],
  [[NaN],"NaN"],[[Infinity],"Infinity"],[[-Infinity],"-Infinity"]
];
const big=[[[1n],"1"],[[-1n],"-1"]];

function monitor(ctx,row,mode,spec,source) {
  const {path}=row;
  const expected=spec.big?big:scalars;
  assert.equal(expected.length,spec.probes,path);
  const callable=ctx[spec.kind];
  const compared=sameChecks(ctx,path,expected.map(([,s])=>[s,s]));
  return result=>{
    assert.equal(result,undefined,path);
    assert.equal(ctx[spec.kind],callable,path);
    compared();
    instrument(row,mode,spec,source,other=>{
      let seen=0;
      other[spec.kind]=new Proxy(other[spec.kind],{
        apply(fn,base,args) {
          assert.ok(seen<expected.length,path);
          const [input,spelling]=expected[seen++];
          assert.equal(args.length,input.length,path);
          if (args.length) assert.ok(Object.is(args[0],input[0]),path);
          const text=String(args[0]);
          assert.equal(text,spelling,path);
          const converted=spec.kind==="escape"?encodedUnits(text):decodedUnits(text);
          assert.equal(converted,spelling,path);
          const actual=Reflect.apply(fn,base,args);
          assert.equal(actual,converted,path);
          return actual;
        }
      });
      return value=>{
        assert.equal(value,undefined,path);
        assert.equal(seen,expected.length,path);
      };
    });
  };
}
export const annexEscapeScalar=makeObserver(cases,monitor);
