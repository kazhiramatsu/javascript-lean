// Run only after the original uninstrumented Script passes. Inspect
// descriptors on a separate realm so the observer never trips a getter.
import assert from "node:assert/strict";
import { Script } from "node:vm";

const timeout = {timeout:1000};
const install = new Script(`"use strict";
const subclassTrace = (() => {
  const calls = [];
  const results = new Set();
  const checked = new Set();
  let target;
  function kind(value) {
    return value === null ? "null" : typeof value;
  }
  function classify(receiver, ctor) {
    const own = Object.getOwnPropertyDescriptor(receiver,"constructor");
    const desc = own ?? Object.getOwnPropertyDescriptor(Object.getPrototypeOf(receiver),"constructor");
    const scope = own ? "own" : "inherited";
    if (desc.get) return scope + ".getter";
    if (typeof desc.value === "function") {
      assert.sameValue(Object.getPrototypeOf(desc.value),ctor);
    }
    const species = typeof desc.value === "object" && desc.value !== null &&
      Object.getOwnPropertyDescriptor(desc.value,Symbol.species);
    if (species) return scope + ".species." + (species.get ? "getter" : kind(species.value));
    return scope + "." + kind(desc.value);
  }
  for (const isStatic of [false,true]) {
    const key = isStatic ? "checkSubclassingIgnoredStatic" : "checkSubclassingIgnored";
    const test = TemporalHelpers[key];
    TemporalHelpers[key] = function (ctor,...args) {
      const method = args[isStatic ? 0 : 1];
      const holder = isStatic ? ctor : ctor.prototype;
      const operation = Object.getOwnPropertyDescriptor(holder,method).value;
      const verify = args.pop();
      assert.sameValue(target,undefined);
      target = [ctor.name,method,isStatic];
      holder[method] = function (...values) {
        const tag = isStatic ? (typeof this === "function" && Object.getPrototypeOf(this) === ctor
          ? "subclass" : kind(this)) : classify(this,ctor);
        const result = Reflect.apply(operation,this,values);
        assert.sameValue(Object.getPrototypeOf(result),ctor.prototype);
        assert.notSameValue(result,this);
        assert.sameValue(results.has(result),false);
        results.add(result);
        calls.push(tag);
        return result;
      };
      try {
        return Reflect.apply(test,this,[ctor,...args,result => {
          assert.sameValue(results.has(result),true);
          assert.sameValue(checked.has(result),false);
          checked.add(result);
          return verify(result);
        }]);
      } finally {
        holder[method] = operation;
      }
    };
  }
  return () => [target,calls,results.size,checked.size];
})();`);
const report = new Script("JSON.stringify(subclassTrace())");
const primitives = ["boolean","string","symbol","number","bigint"];
const all = ["undefined","null",...primitives,"object"];
const staticCalls = [...all,...all.map(() => "function"),"subclass"];
const instanceCalls = [
  ...["null",...primitives].map(t => "own."+t),
  "inherited.undefined","own.getter","inherited.function",
  ...all.map(() => "own.species.function"),
  ...[...primitives,"object"].map(t => "own.species."+t),
  "inherited.species.null","inherited.species.undefined","own.species.getter",
];

export function observeSubclass({path},script,ctx) {
  const parts = path.split("/");
  const isStatic = parts.at(-3) !== "prototype";
  const ctor = parts.at(isStatic ? -3 : -4);
  install.runInContext(ctx,timeout);
  script.runInContext(ctx,timeout);
  const info = JSON.parse(report.runInContext(ctx,timeout));
  assert.deepEqual(info,[[ctor,parts.at(-2),isStatic],
    isStatic ? staticCalls : instanceCalls,isStatic ? 17 : 26,isStatic ? 17 : 25],path);
}
