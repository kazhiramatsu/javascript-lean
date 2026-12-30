import assert from "node:assert/strict";
import { makeObserver, noFailure, sameChecks, bindings } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/async-functions/length.js",{"sha256":"f9358660c9556a26706d8566aa66e2c59fc83e8fd307a4115d9cb4221cd664e8","kind":"sm-async-length","probes":4,"profile":"formalPatterns"}],
  ["test/language/destructuring/binding/syntax/array-elements-with-initializer.js",{"sha256":"35d7715ba6ab97ec510c98935b41a307802d6e9be4b7d8abf4e8057178233867","kind":"array-elements-with-initializer","probes":0,"profile":"formalPatterns"}],
  ["test/language/destructuring/binding/syntax/array-elements-with-object-patterns.js",{"sha256":"b004cce100ba09d6644b2e3ee35d347e7dd57344e59a6c52de3b927cbdfe2ce0","kind":"array-elements-with-object-patterns","probes":0,"profile":"formalPatterns"}],
  ["test/language/destructuring/binding/syntax/array-elements-without-initializer.js",{"sha256":"6d989e8a2af51e3cc2fbed8772a22ed51491b29924a2f841c83e732bab321d37","kind":"array-elements-without-initializer","probes":0,"profile":"formalPatterns"}],
  ["test/language/destructuring/binding/syntax/array-pattern-with-elisions.js",{"sha256":"37a93dab0a699760edb5cd633dfd286001842b3852528bee40d96c74ae931915","kind":"array-pattern-with-elisions","probes":0,"profile":"formalPatterns"}],
  ["test/language/destructuring/binding/syntax/array-pattern-with-no-elements.js",{"sha256":"b4d1082b830aa92f9c44098b034135a6b9cf20fb360f6d6d0ae59ebada63d2ca","kind":"array-pattern-with-no-elements","probes":0,"profile":"formalPatterns"}],
  ["test/language/destructuring/binding/syntax/array-rest-elements.js",{"sha256":"37b1cf6baabb65f5b72e6a1679632d5c3422948872e3b9917552c35b14153dbe","kind":"array-rest-elements","probes":0,"profile":"formalPatterns"}],
  ["test/language/destructuring/binding/syntax/destructuring-array-parameters-function-arguments-length.js",{"sha256":"08646cfb3ad73206b2593b0f2ce1774794d30e5d19b414afd39658803a6284a1","kind":"destructuring-array-parameters-function-arguments-length","probes":6,"profile":"formalPatterns"}],
  ["test/language/destructuring/binding/syntax/destructuring-object-parameters-function-arguments-length.js",{"sha256":"7d4685124c8a6e863958deb42cc96edf0aae75450b9e425fb910bdc0fcaa46f1","kind":"destructuring-object-parameters-function-arguments-length","probes":6,"profile":"formalPatterns"}],
  ["test/language/destructuring/binding/syntax/object-pattern-with-no-property-list.js",{"sha256":"f1abe95180187905d7221edb53f9044d8f424bd429ad2e1e7620c9838f374919","kind":"object-pattern-with-no-property-list","probes":0,"profile":"formalPatterns"}],
  ["test/language/destructuring/binding/syntax/property-list-bindings-elements.js",{"sha256":"cc27ef83e4c078d4989b8411bda336dc4ce16f374c7eefc047cfd247d5ee894a","kind":"property-list-bindings-elements","probes":0,"profile":"formalPatterns"}],
  ["test/language/destructuring/binding/syntax/property-list-followed-by-a-single-comma.js",{"sha256":"fdeabc72b91c29f8a534f52372183733340c11aedd577a5b6f00348657e8ddf5","kind":"property-list-followed-by-a-single-comma","probes":0,"profile":"formalPatterns"}],
  ["test/language/destructuring/binding/syntax/property-list-single-name-bindings.js",{"sha256":"ac40f39fef67f9261174768cc23999d253b173c0c499dbfd27dd54dacee7226e","kind":"property-list-single-name-bindings","probes":0,"profile":"formalPatterns"}],
  ["test/language/destructuring/binding/syntax/property-list-with-property-list.js",{"sha256":"0351e6be8a11add785cc04df01ac5c69e491ca5c029c0002cca52aa7301d18f2","kind":"property-list-with-property-list","probes":0,"profile":"formalPatterns"}],
  ["test/language/destructuring/binding/syntax/recursive-array-and-object-patterns.js",{"sha256":"06ac87c3c5ac41416bfe76a19474fef33019da94488be748296f2f4b1cbcc1c0","kind":"recursive-array-and-object-patterns","probes":0,"profile":"formalPatterns"}],
  ["test/language/rest-parameters/array-pattern.js",{"sha256":"be31dd32641fababc321629af07af851ae76300599ebc6d3dc04352b87b6f038","kind":"array-pattern","probes":0,"profile":"formalPatterns"}],
  ["test/language/rest-parameters/object-pattern.js",{"sha256":"3ab0743806cd7ae6fdabc3bc6e2a7e5c957932d5ba154fb049a939f98c6b357d","kind":"object-pattern","probes":0,"profile":"formalPatterns"}],
]);


// Retain all declarations including shadowed names. The winning binding
// is selected from the right, then installed in surviving source order.
const declarations = {
  "sm-async-length": [],
  "array-elements-with-initializer": [["fn1",1],["fn2",1],["fn3",1]],
  "array-elements-with-object-patterns": [["fn1",1],["fn2",1],["fn3",1],["fn4",1]],
  "array-elements-without-initializer": [["fn1",1],["fn2",1],["fn3",1]],
  "array-pattern-with-elisions": [["fn1",1],["fn2",1]],
  "array-pattern-with-no-elements": [["fn",1]],
  "array-rest-elements": [["fn1",1],["fn2",1],["fn3",1],["fn4",1],["fn5",1]],
  "destructuring-array-parameters-function-arguments-length": [],
  "destructuring-object-parameters-function-arguments-length": [],
  "object-pattern-with-no-property-list": [["fn",1]],
  "property-list-bindings-elements": [["fna",1],["fnb",1],["fnc",1],["fnd",1],["fne",1],["fnf",1]],
  "property-list-followed-by-a-single-comma": [["fn1",1],["fn2",1],["fn3",1]],
  "property-list-single-name-bindings": [["fna",1],["fnb",1],["fnc",1],["fnd",1]],
  "property-list-with-property-list": [["fn1",1],["fn2",3],["fn3",1]],
  "recursive-array-and-object-patterns": [["fn1",1],["fn2",1],["fn3",1],["fn4",3],["fn4",1]],
  "array-pattern": [["empty",0],["emptyWithArray",0],["emptyWithObject",0],["emptyWithRest",0],["emptyWithLeading",1],["singleElement",0],["singleElementWithInitializer",0],["singleElementWithArray",0],["singleElementWithObject",0],["singleElementWithRest",0],["singleElementWithLeading",1],["multiElement",0],["multiElementWithInitializer",0],["multiElementWithArray",0],["multiElementWithObject",0],["multiElementWithRest",0],["multiElementWithLeading",2]],
  "object-pattern": [["empty",0],["emptyWithArray",0],["emptyWithObject",0],["emptyWithLeading",1],["singleElement",0],["singleElementWithInitializer",0],["singleElementWithArray",0],["singleElementWithObject",0],["singleElementWithLeading",1],["multiElement",0],["multiElementWithInitializer",0],["multiElementWithArray",0],["multiElementWithObject",0],["multiElementWithLeading",2]],
};

function monitor(ctx,{path},mode,{kind,probes}) {
  const definitions = declarations[kind];
  const fresh = new Set(Reflect.ownKeys(ctx));
  const proto = ctx.Function.prototype, objectProto = ctx.Object.prototype;
  const unique = definitions.filter(([name],i) =>
    !definitions.slice(i+1).some(([later]) => later === name));
  for (const [name] of unique) assert.equal(name in ctx,false,path);
  const pass = noFailure(ctx,path);
  const checks = kind === "sm-async-length" ? [0,1,3,3] : Array(probes).fill(1);
  assert.equal(checks.length,probes,path);
  const check = sameChecks(ctx,path,checks.map(n=>[n,n]));
  return result => {
    pass();
    check();
    assert.equal(result,!probes && mode === "strict" ? "use strict" : undefined,path);
    const actual = new Map();
    const pairs = new Set();
    for (const [name,n] of unique) {
      const fn = ctx[name];
      assert.equal(typeof fn,"function",path);
      assert.equal(Object.getPrototypeOf(fn),proto,path);
      assert.deepEqual(Object.getOwnPropertyDescriptor(fn,"length"),
        {value:n,writable:false,enumerable:false,configurable:true},path);
      assert.deepEqual(Object.getOwnPropertyDescriptor(fn,"name"),
        {value:name,writable:false,enumerable:false,configurable:true},path);
      const obj = fn.prototype;
      assert.equal(Object.getPrototypeOf(obj),objectProto,path);
      assert.deepEqual(Object.getOwnPropertyDescriptor(fn,"prototype"),
        {value:obj,writable:true,enumerable:false,configurable:false},path);
      assert.deepEqual(Object.getOwnPropertyDescriptor(obj,"constructor"),
        {value:fn,writable:true,enumerable:false,configurable:true},path);
      assert.equal(obj.constructor,fn,path);
      pairs.add(fn);
      pairs.add(obj);
      actual.set(name,fn);
    }
    assert.equal(pairs.size,actual.size*2,path);
    const added = Reflect.ownKeys(ctx).filter(k => !fresh.has(k));
    assert.equal(added.length,actual.size,path);
    for (const k of added) assert.ok(actual.has(k),path);
    bindings(ctx,path,[...actual.keys()],actual);
  };
}

export const formalPatterns = makeObserver(cases,monitor);
