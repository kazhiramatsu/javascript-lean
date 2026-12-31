import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { nativeGate, nativeTargets, mathInventory } from "./function-builtin-prototype.mjs";

const profile = "functionBuiltinConstruct";
const cases = new Map([
  ["test/staging/sm/Function/builtin-no-construct.js",Object.freeze({
    profile,sha256:"56980dfe3731eb16731fa33528bbb257c4b62a011cabe3eb890d649792cb5d1d"
  })]
]);
const gate = nativeGate(cases,profile);

export function verifyEval(row,name,harness) {
  if (name !== profile) return false;
  assert.deepEqual(row.features,[],row.path);
  return gate.verifyEval(row,name,harness);
}

// Generated from the Lean inventories in FunctionBuiltinConstruct.catalog
// by ShowBuiltinHosts.lean. Each row is owner, property, name and arity.
const data = [
  ["globalThis","eval","eval",1],
  ["globalThis","isFinite","isFinite",1],
  ["globalThis","isNaN","isNaN",1],
  ["globalThis","parseFloat","parseFloat",1],
  ["globalThis","parseInt","parseInt",2],
  ["globalThis","decodeURI","decodeURI",1],
  ["globalThis","decodeURIComponent","decodeURIComponent",1],
  ["globalThis","encodeURI","encodeURI",1],
  ["globalThis","encodeURIComponent","encodeURIComponent",1],
  ["JSON","parse","parse",2],
  ["JSON","stringify","stringify",3],
  ["JSON","isRawJSON","isRawJSON",1],
  ["JSON","rawJSON","rawJSON",1],
  ["Math","random","random",0],
  ["Math","abs","abs",1],
  ["Math","acos","acos",1],
  ["Math","acosh","acosh",1],
  ["Math","asin","asin",1],
  ["Math","asinh","asinh",1],
  ["Math","atan","atan",1],
  ["Math","atanh","atanh",1],
  ["Math","cbrt","cbrt",1],
  ["Math","ceil","ceil",1],
  ["Math","clz32","clz32",1],
  ["Math","cos","cos",1],
  ["Math","cosh","cosh",1],
  ["Math","exp","exp",1],
  ["Math","expm1","expm1",1],
  ["Math","floor","floor",1],
  ["Math","fround","fround",1],
  ["Math","f16round","f16round",1],
  ["Math","log","log",1],
  ["Math","log1p","log1p",1],
  ["Math","log10","log10",1],
  ["Math","log2","log2",1],
  ["Math","round","round",1],
  ["Math","sign","sign",1],
  ["Math","sin","sin",1],
  ["Math","sinh","sinh",1],
  ["Math","sqrt","sqrt",1],
  ["Math","tan","tan",1],
  ["Math","tanh","tanh",1],
  ["Math","trunc","trunc",1],
  ["Math","atan2","atan2",2],
  ["Math","hypot","hypot",2],
  ["Math","imul","imul",2],
  ["Math","max","max",2],
  ["Math","min","min",2],
  ["Math","pow","pow",2],
  ["Proxy","revocable","revocable",2],
  ["Object","entries","entries",1],
  ["Object","freeze","freeze",1],
  ["Object","fromEntries","fromEntries",1],
  ["Object","getOwnPropertyDescriptors","getOwnPropertyDescriptors",1],
  ["Object","getOwnPropertyNames","getOwnPropertyNames",1],
  ["Object","getOwnPropertySymbols","getOwnPropertySymbols",1],
  ["Object","getPrototypeOf","getPrototypeOf",1],
  ["Object","isExtensible","isExtensible",1],
  ["Object","isFrozen","isFrozen",1],
  ["Object","isSealed","isSealed",1],
  ["Object","keys","keys",1],
  ["Object","preventExtensions","preventExtensions",1],
  ["Object","seal","seal",1],
  ["Object","values","values",1],
  ["Object","assign","assign",2],
  ["Object","create","create",2],
  ["Object","defineProperties","defineProperties",2],
  ["Object","getOwnPropertyDescriptor","getOwnPropertyDescriptor",2],
  ["Object","groupBy","groupBy",2],
  ["Object","hasOwn","hasOwn",2],
  ["Object","is","is",2],
  ["Object","setPrototypeOf","setPrototypeOf",2],
  ["Object","defineProperty","defineProperty",3],
  ["Object.prototype","toLocaleString","toLocaleString",0],
  ["Object.prototype","toString","toString",0],
  ["Object.prototype","valueOf","valueOf",0],
  ["Object.prototype","hasOwnProperty","hasOwnProperty",1],
  ["Object.prototype","isPrototypeOf","isPrototypeOf",1],
  ["Object.prototype","propertyIsEnumerable","propertyIsEnumerable",1],
  ["Object.prototype","__defineGetter__","__defineGetter__",2],
  ["Object.prototype","__defineSetter__","__defineSetter__",2],
  ["Object.prototype","__lookupGetter__","__lookupGetter__",1],
  ["Object.prototype","__lookupSetter__","__lookupSetter__",1],
  ["Function","prototype","",0],
  ["Function.prototype","toString","toString",0],
  ["Function.prototype","bind","bind",1],
  ["Function.prototype","call","call",1],
  ["Function.prototype","apply","apply",2],
  ["Array","of","of",0],
  ["Array","from","from",1],
  ["Array","isArray","isArray",1],
  ["Array.prototype","entries","entries",0],
  ["Array.prototype","flat","flat",0],
  ["Array.prototype","keys","keys",0],
  ["Array.prototype","pop","pop",0],
  ["Array.prototype","reverse","reverse",0],
  ["Array.prototype","shift","shift",0],
  ["Array.prototype","toLocaleString","toLocaleString",0],
  ["Array.prototype","toReversed","toReversed",0],
  ["Array.prototype","toString","toString",0],
  ["Array.prototype","values","values",0],
  ["Array.prototype","at","at",1],
  ["Array.prototype","concat","concat",1],
  ["Array.prototype","every","every",1],
  ["Array.prototype","fill","fill",1],
  ["Array.prototype","filter","filter",1],
  ["Array.prototype","find","find",1],
  ["Array.prototype","findIndex","findIndex",1],
  ["Array.prototype","findLast","findLast",1],
  ["Array.prototype","findLastIndex","findLastIndex",1],
  ["Array.prototype","flatMap","flatMap",1],
  ["Array.prototype","forEach","forEach",1],
  ["Array.prototype","includes","includes",1],
  ["Array.prototype","indexOf","indexOf",1],
  ["Array.prototype","join","join",1],
  ["Array.prototype","lastIndexOf","lastIndexOf",1],
  ["Array.prototype","map","map",1],
  ["Array.prototype","push","push",1],
  ["Array.prototype","reduce","reduce",1],
  ["Array.prototype","reduceRight","reduceRight",1],
  ["Array.prototype","some","some",1],
  ["Array.prototype","sort","sort",1],
  ["Array.prototype","toSorted","toSorted",1],
  ["Array.prototype","unshift","unshift",1],
  ["Array.prototype","copyWithin","copyWithin",2],
  ["Array.prototype","slice","slice",2],
  ["Array.prototype","splice","splice",2],
  ["Array.prototype","toSpliced","toSpliced",2],
  ["Array.prototype","with","with",2],
  ["Array","fromAsync","fromAsync",1],
  ["String","fromCharCode","fromCharCode",1],
  ["String","fromCodePoint","fromCodePoint",1],
  ["String","raw","raw",1],
  ["String.prototype","isWellFormed","isWellFormed",0],
  ["String.prototype","normalize","normalize",0],
  ["String.prototype","toLocaleLowerCase","toLocaleLowerCase",0],
  ["String.prototype","toLocaleUpperCase","toLocaleUpperCase",0],
  ["String.prototype","toLowerCase","toLowerCase",0],
  ["String.prototype","toString","toString",0],
  ["String.prototype","toUpperCase","toUpperCase",0],
  ["String.prototype","toWellFormed","toWellFormed",0],
  ["String.prototype","trim","trim",0],
  ["String.prototype","trimEnd","trimEnd",0],
  ["String.prototype","trimStart","trimStart",0],
  ["String.prototype","valueOf","valueOf",0],
  ["String.prototype","at","at",1],
  ["String.prototype","charAt","charAt",1],
  ["String.prototype","charCodeAt","charCodeAt",1],
  ["String.prototype","codePointAt","codePointAt",1],
  ["String.prototype","concat","concat",1],
  ["String.prototype","endsWith","endsWith",1],
  ["String.prototype","includes","includes",1],
  ["String.prototype","indexOf","indexOf",1],
  ["String.prototype","lastIndexOf","lastIndexOf",1],
  ["String.prototype","localeCompare","localeCompare",1],
  ["String.prototype","match","match",1],
  ["String.prototype","matchAll","matchAll",1],
  ["String.prototype","padEnd","padEnd",1],
  ["String.prototype","padStart","padStart",1],
  ["String.prototype","repeat","repeat",1],
  ["String.prototype","search","search",1],
  ["String.prototype","startsWith","startsWith",1],
  ["String.prototype","replace","replace",2],
  ["String.prototype","replaceAll","replaceAll",2],
  ["String.prototype","slice","slice",2],
  ["String.prototype","split","split",2],
  ["String.prototype","substring","substring",2],
  ["String.prototype","substr","substr",2],
  ["String.prototype","trimLeft","trimStart",0],
  ["String.prototype","trimRight","trimEnd",0],
  ["String.prototype","anchor","anchor",1],
  ["String.prototype","fontcolor","fontcolor",1],
  ["String.prototype","fontsize","fontsize",1],
  ["String.prototype","link","link",1],
  ["String.prototype","big","big",0],
  ["String.prototype","blink","blink",0],
  ["String.prototype","bold","bold",0],
  ["String.prototype","fixed","fixed",0],
  ["String.prototype","italics","italics",0],
  ["String.prototype","small","small",0],
  ["String.prototype","strike","strike",0],
  ["String.prototype","sub","sub",0],
  ["String.prototype","sup","sup",0],
  ["Boolean.prototype","toString","toString",0],
  ["Boolean.prototype","valueOf","valueOf",0],
  ["Number","isFinite","isFinite",1],
  ["Number","isInteger","isInteger",1],
  ["Number","isNaN","isNaN",1],
  ["Number","isSafeInteger","isSafeInteger",1],
  ["Number","parseFloat","parseFloat",1],
  ["Number","parseInt","parseInt",2],
  ["Number.prototype","toLocaleString","toLocaleString",0],
  ["Number.prototype","valueOf","valueOf",0],
  ["Number.prototype","toExponential","toExponential",1],
  ["Number.prototype","toFixed","toFixed",1],
  ["Number.prototype","toPrecision","toPrecision",1],
  ["Number.prototype","toString","toString",1],
  ["Date","now","now",0],
  ["Date","parse","parse",1],
  ["Date","UTC","UTC",7],
  ["Date.prototype","getDate","getDate",0],
  ["Date.prototype","getDay","getDay",0],
  ["Date.prototype","getFullYear","getFullYear",0],
  ["Date.prototype","getHours","getHours",0],
  ["Date.prototype","getMilliseconds","getMilliseconds",0],
  ["Date.prototype","getMinutes","getMinutes",0],
  ["Date.prototype","getMonth","getMonth",0],
  ["Date.prototype","getSeconds","getSeconds",0],
  ["Date.prototype","getTime","getTime",0],
  ["Date.prototype","getTimezoneOffset","getTimezoneOffset",0],
  ["Date.prototype","getUTCDate","getUTCDate",0],
  ["Date.prototype","getUTCDay","getUTCDay",0],
  ["Date.prototype","getUTCFullYear","getUTCFullYear",0],
  ["Date.prototype","getUTCHours","getUTCHours",0],
  ["Date.prototype","getUTCMilliseconds","getUTCMilliseconds",0],
  ["Date.prototype","getUTCMinutes","getUTCMinutes",0],
  ["Date.prototype","getUTCMonth","getUTCMonth",0],
  ["Date.prototype","getUTCSeconds","getUTCSeconds",0],
  ["Date.prototype","toDateString","toDateString",0],
  ["Date.prototype","toISOString","toISOString",0],
  ["Date.prototype","toLocaleDateString","toLocaleDateString",0],
  ["Date.prototype","toLocaleString","toLocaleString",0],
  ["Date.prototype","toLocaleTimeString","toLocaleTimeString",0],
  ["Date.prototype","toString","toString",0],
  ["Date.prototype","toTimeString","toTimeString",0],
  ["Date.prototype","toUTCString","toUTCString",0],
  ["Date.prototype","valueOf","valueOf",0],
  ["Date.prototype","setDate","setDate",1],
  ["Date.prototype","setMilliseconds","setMilliseconds",1],
  ["Date.prototype","setTime","setTime",1],
  ["Date.prototype","setUTCDate","setUTCDate",1],
  ["Date.prototype","setUTCMilliseconds","setUTCMilliseconds",1],
  ["Date.prototype","toJSON","toJSON",1],
  ["Date.prototype","setMonth","setMonth",2],
  ["Date.prototype","setSeconds","setSeconds",2],
  ["Date.prototype","setUTCMonth","setUTCMonth",2],
  ["Date.prototype","setUTCSeconds","setUTCSeconds",2],
  ["Date.prototype","setFullYear","setFullYear",3],
  ["Date.prototype","setMinutes","setMinutes",3],
  ["Date.prototype","setUTCFullYear","setUTCFullYear",3],
  ["Date.prototype","setUTCMinutes","setUTCMinutes",3],
  ["Date.prototype","setHours","setHours",4],
  ["Date.prototype","setUTCHours","setUTCHours",4],
  ["Date.prototype","getYear","getYear",0],
  ["Date.prototype","setYear","setYear",1],
  ["Date.prototype","toGMTString","toUTCString",0],
  ["RegExp","escape","escape",1],
  ["RegExp.prototype","toString","toString",0],
  ["RegExp.prototype","exec","exec",1],
  ["RegExp.prototype","test","test",1],
  ["RegExp.prototype","compile","compile",2],
  ["Error.prototype","toString","toString",0],
  ["Error","isError","isError",1],
  ["Error","captureStackTrace","captureStackTrace",2]
];

const omitted = new Set(["constructor","arguments","caller"]);
const regexpAliases = [
  "input","$_","lastMatch","$&","lastParen","$+","leftContext","$`","rightContext","$'",
  "$1","$2","$3","$4","$5","$6","$7","$8","$9"
];

// Even a constructor whose body throws TypeError can be used as newTarget.
// Use a forwarding-free target with a distinctive trap and never run a body.
function notConstructor(ctx,path,method) {
  const trap = {};
  const target = new Proxy(ctx.Object,{ construct() { throw trap; } });
  let caught;
  try {
    ctx.Reflect.construct(target,[],method);
  } catch (error) {
    caught = error;
  }
  assert.notEqual(caught,trap,path);
  assert.equal(caught?.constructor,ctx.TypeError,path);
}

function checkMethod(ctx,path,method,name,n) {
  assert.equal(typeof method,"function",path);
  assert.equal(method.name,name,path);
  assert.equal(method.length,n,path);
  notConstructor(ctx,path,method);
}

function surface(ctx,path) {
  const {ctors,funcs} = nativeTargets(ctx,path);
  const {count} = mathInventory(ctx,path);
  assert.equal(count,36,path);
  const expected = [];
  const subjects = [["JSON",ctx.JSON],["Math",ctx.Math],["Proxy",ctx.Proxy]];
  for (const c of ctors) {
    const link = Object.getOwnPropertyDescriptor(c,"prototype");
    assert.equal(link.writable,false,path);
    assert.equal(link.enumerable,false,path);
    assert.equal(link.configurable,false,path);
    assert.equal(link.value,c.prototype,path);
    subjects.push([c.name,c],[c.name+".prototype",c.prototype]);
  }
  assert.equal(subjects.length,33,path);
  const rows = [];
  let keys = 0, skips = 0;
  for (const [owner,obj] of subjects) {
    const methods = new Map(data.filter(r => r[0] === owner).map(r => [r[1],r]));
    const names = Array.from(ctx.Object.getOwnPropertyNames(obj));
    keys += names.length;
    for (const label of names) {
      if (omitted.has(label)) {
        skips++;
        continue;
      }
      const d = Object.getOwnPropertyDescriptor(obj,label);
      const value = obj[label];
      if (methods.has(label)) {
        const [, ,name,n] = methods.get(label);
        assert.equal(d.value,value,path);
        checkMethod(ctx,path,value,name,n);
        rows.push(value);
        methods.delete(label);
      } else {
        assert.notEqual(typeof value,"function",path);
        if (!("value" in d)) {
          if (owner === "Object.prototype" && label === "__proto__")
            assert.equal(value,null,path);
          else if (owner === "RegExp" && regexpAliases.includes(label))
            assert.equal(typeof value,"string",path);
          else if (owner === "RegExp.prototype") {
            if (label === "source" || label === "flags") assert.equal(typeof value,"string",path);
            else {
              assert.ok(["dotAll","global","hasIndices","ignoreCase","multiline",
                "sticky","unicode","unicodeSets"].includes(label),path);
              assert.equal(value,undefined,path);
            }
          } else assert.fail(path);
        }
      }
    }
    assert.equal(methods.size,0,path);
  }
  assert.equal(keys,373,path);
  assert.equal(skips,17,path);
  assert.equal(rows.length,245,path);
  expected.push(ctx.Function.prototype,...rows);
  const globals = data.filter(row => row[0] === "globalThis");
  assert.equal(globals.length,funcs.length,path);
  for (const [i,[,key,name,arity]] of globals.entries()) {
    assert.equal(ctx[key],funcs[i],path);
    checkMethod(ctx,path,funcs[i],name,arity);
    expected.push(funcs[i]);
  }
  assert.equal(expected.length,255,path);
  return { ctors, funcs, expected };
}

export const functionBuiltinConstruct = makeObserver(cases,(ctx,row,mode,site,source) => {
  gate.requireSource(row,site,source);
  const {path} = row;
  const {ctors,funcs,expected} = surface(ctx,path);
  let seen = 0;
  const failures = new Set();
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,receiver,args) {
      const list = Array.from(args);
      assert.ok(seen < expected.length,path);
      assert.equal(list.length,2,path);
      assert.equal(list[0],ctx.TypeError,path);
      assert.equal(typeof list[1],"function",path);
      let calls = 0;
      list[1] = new Proxy(list[1],{
        apply(callback,self,actuals) {
          assert.deepEqual(Array.from(actuals),[],path);
          calls++;
          try {
            Reflect.apply(callback,self,actuals);
          } catch (error) {
            assert.equal(Object.getPrototypeOf(error),ctx.TypeError.prototype,path);
            assert.equal(error.constructor,ctx.TypeError,path);
            failures.add(error);
            throw error;
          }
          assert.fail(path);
        }
      });
      const output = Reflect.apply(fn,receiver,list);
      assert.equal(calls,1,path);
      assert.equal(output,undefined,path);
      seen++;
      return output;
    }
  });
  return () => {
    assert.equal(seen,expected.length,path);
    assert.equal(failures.size,expected.length,path);
    assert.deepEqual(Array.from(ctx.builtin_ctors),ctors,path);
    assert.deepEqual(Array.from(ctx.builtin_funcs),funcs,path);
    assert.equal(ctx.i,funcs.length,path);
  };
});
