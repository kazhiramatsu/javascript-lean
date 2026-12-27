import assert from "node:assert/strict";
import { Script } from "node:vm";

const plans = new Map([
  ["test/language/expressions/async-function/named-reassign-fn-name-in-body-in-arrow.js",{profile:"asyncNamedScopeSloppy",strings:false,checks:2}],
  ["test/language/expressions/async-function/named-reassign-fn-name-in-body-in-eval.js",{profile:"asyncNamedScopeSloppy",strings:true,checks:2}],
  ["test/language/expressions/async-function/named-reassign-fn-name-in-body.js",{profile:"asyncNamedScopeSloppy",strings:false,checks:2}],
  ["test/language/expressions/async-function/named-strict-error-reassign-fn-name-in-body-in-arrow.js",{profile:"asyncNamedScopeStrict",strings:false,checks:3}],
  ["test/language/expressions/async-function/named-strict-error-reassign-fn-name-in-body-in-eval.js",{profile:"asyncNamedScopeStrict",strings:true,checks:3}],
  ["test/language/expressions/async-function/named-strict-error-reassign-fn-name-in-body.js",{profile:"asyncNamedScopeStrict",strings:false,checks:3}],
  ["test/language/expressions/async-generator/named-no-strict-reassign-fn-name-in-body-in-arrow.js",{profile:"asyncNamedScopeSloppy",strings:false,checks:2}],
  ["test/language/expressions/async-generator/named-no-strict-reassign-fn-name-in-body-in-eval.js",{profile:"asyncNamedScopeSloppy",strings:true,checks:2}],
  ["test/language/expressions/async-generator/named-no-strict-reassign-fn-name-in-body.js",{profile:"asyncNamedScopeSloppy",strings:false,checks:2}],
  ["test/language/expressions/async-generator/named-strict-error-reassign-fn-name-in-body-in-arrow.js",{profile:"asyncNamedScopeStrict",strings:false,checks:3}],
  ["test/language/expressions/async-generator/named-strict-error-reassign-fn-name-in-body-in-eval.js",{profile:"asyncNamedScopeStrict",strings:true,checks:3}],
  ["test/language/expressions/async-generator/named-strict-error-reassign-fn-name-in-body.js",{profile:"asyncNamedScopeStrict",strings:false,checks:3}],
  ["test/language/expressions/function/named-no-strict-reassign-fn-name-in-body-in-arrow.js",{profile:"namedScopeSloppy",strings:false,checks:2}],
  ["test/language/expressions/function/named-no-strict-reassign-fn-name-in-body-in-eval.js",{profile:"namedScopeSloppy",strings:true,checks:2}],
  ["test/language/expressions/function/named-no-strict-reassign-fn-name-in-body.js",{profile:"namedScopeSloppy",strings:false,checks:2}],
  ["test/language/expressions/function/named-strict-error-reassign-fn-name-in-body-in-arrow.js",{profile:"namedScopeStrict",strings:false,checks:2}],
  ["test/language/expressions/function/named-strict-error-reassign-fn-name-in-body-in-eval.js",{profile:"namedScopeStrict",strings:true,checks:2}],
  ["test/language/expressions/function/named-strict-error-reassign-fn-name-in-body.js",{profile:"namedScopeStrict",strings:false,checks:2}],
  ["test/language/expressions/generators/named-no-strict-reassign-fn-name-in-body-in-arrow.js",{profile:"namedScopeSloppy",strings:false,checks:2}],
  ["test/language/expressions/generators/named-no-strict-reassign-fn-name-in-body-in-eval.js",{profile:"namedScopeSloppy",strings:true,checks:2}],
  ["test/language/expressions/generators/named-no-strict-reassign-fn-name-in-body.js",{profile:"namedScopeSloppy",strings:false,checks:2}],
  ["test/language/expressions/generators/named-strict-error-reassign-fn-name-in-body-in-arrow.js",{profile:"namedScopeStrict",strings:false,checks:2}],
  ["test/language/expressions/generators/named-strict-error-reassign-fn-name-in-body-in-eval.js",{profile:"namedScopeStrict",strings:true,checks:2}],
  ["test/language/expressions/generators/named-strict-error-reassign-fn-name-in-body.js",{profile:"namedScopeStrict",strings:false,checks:2}],
]);

export const namedScopeFor = path => plans.get(path)?.profile;

export const namedScopeProfile = profile =>
  profile === "namedScopeSloppy" || profile === "namedScopeStrict" ||
  profile === "asyncNamedScopeSloppy" || profile === "asyncNamedScopeStrict";

export function namedScopeEval(row,profile) {
  if (!namedScopeProfile(profile)) return false;
  const plan = plans.get(row.path);
  assert.ok(plan,row.path);
  assert.equal(profile,plan.profile,row.path);
  return plan.strings;
}

export function namedScopeMetadata(row,profile) {
  const strings = namedScopeEval(row,profile);
  const {path} = row;
  assert.ok(namedScopeProfile(profile),path);
  const asynchronous = profile.startsWith("async");
  const strict = profile.endsWith("Strict");
  const flag = strict ? "onlyStrict" : "noStrict";
  const extras = asynchronous ? ["asyncHelpers.js"] : [];
  assert.deepEqual([row.phase,row.type,row.modes],["positive",null,[strict ? "strict" : "sloppy"]],path);
  assert.deepEqual(row.flags,asynchronous ? ["generated","async",flag] : ["generated",flag],path);
  assert.deepEqual(row.includes,extras,path);
  assert.deepEqual(row.harness,asynchronous
    ? ["assert.js","sta.js","doneprintHandle.js",...extras] : ["assert.js","sta.js"],path);
  return {profile,asynchronous,strict,strings,checks:plans.get(path).checks};
}

const readFinal = new Script("[callCount,ref,TypeError]",{filename:"scope-final-state.js"});

export function monitorNamedScope(ctx,path,plan) {
  assert.deepEqual([plan.profile,plan.strings,plan.checks],
    [plans.get(path)?.profile,plans.get(path)?.strings,plans.get(path)?.checks],path);
  const events = [];
  const observe = (owner,key) => {
    const target = owner[key];
    owner[key] = new Proxy(target,{
      apply(fn,receiver,args) {
        const event = {key,args,ok:false};
        events.push(event);
        event.result = Reflect.apply(fn,receiver,args);
        event.ok = true;
        return event.result;
      }
    });
  };
  observe(ctx.assert,"sameValue");
  observe(ctx.assert,"throws");
  observe(ctx,"assert");
  if (plan.asynchronous) observe(ctx,"$DONE");

  return result => {
    assert.equal(result,undefined,path);
    const [count,ref,typeError] = readFinal.runInContext(ctx,{timeout:1000});
    assert.equal(typeof ref,"function",path);
    assert.equal(ref.name,"BindingIdentifier",path);
    assert.equal(count,1,path);
    const keys = plan.strict
      ? plan.asynchronous ? ["assert","sameValue","sameValue"] : ["throws","sameValue"]
      : ["sameValue","sameValue"];
    assert.equal(keys.length,plan.checks,path);
    if (plan.asynchronous) keys.push("$DONE");
    assert.deepEqual(events.map(e => e.key),keys,path);
    for (const event of events) {
      assert.equal(event.ok,true,path);
      assert.equal(event.result,undefined,path);
    }
    if (plan.asynchronous) assert.equal(events.at(-1).args.length,0,path);
    const first = events[0].args;
    if (!plan.strict) {
      assert.equal(first[0],ref,path);
      assert.equal(first[1],ref,path);
    } else if (plan.asynchronous) {
      assert.equal(first.length,1,path);
      assert.equal(first[0],true,path);
    } else {
      assert.equal(first[0],typeError,path);
      assert.equal(typeof first[1],"function",path);
    }
    for (const event of events.slice(1,plan.checks)) {
      assert.equal(event.args[0],1,path);
      assert.equal(event.args[1],1,path);
    }
  };
}
