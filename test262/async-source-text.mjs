// The only inspected function is the harness assertion. Retain the actual
// throw as a failed attempt even if the caller catches it and tries the
// separate NativeFunction branch. The original script is never rewritten.
import assert from "node:assert/strict";

const base = "test/built-ins/Function/prototype/toString/";
const cases = {
  "AsyncFunction.js": ["asyncSourceDynamic", 1],
  "AsyncGenerator.js": ["asyncSourceDynamic", 1],
  "Function.js": ["asyncSourceDynamic", 1],
  "GeneratorFunction.js": ["asyncSourceDynamic", 1],
  "arrow-function.js": ["asyncSourceText", 3],
  "async-arrow-function.js": ["asyncSourceText", 3],
  "async-function-declaration.js": ["asyncSourceText", 1],
  "async-function-expression.js": ["asyncSourceText", 2],
  "async-generator-declaration.js": ["asyncSourceText", 1],
  "async-generator-expression.js": ["asyncSourceText", 2],
  "async-generator-method-class-expression-static.js": ["asyncSourceText", 3],
  "async-generator-method-class-expression.js": ["asyncSourceText", 3],
  "async-generator-method-class-statement-static.js": ["asyncSourceText", 3],
  "async-generator-method-class-statement.js": ["asyncSourceText", 3],
  "async-generator-method-object.js": ["asyncSourceText", 3],
  "async-method-class-expression-static.js": ["asyncSourceText", 3],
  "async-method-class-expression.js": ["asyncSourceText", 3],
  "async-method-class-statement-static.js": ["asyncSourceText", 3],
  "async-method-class-statement.js": ["asyncSourceText", 3],
  "async-method-object.js": ["asyncSourceText", 3],
  "class-declaration-complex-heritage.js": ["asyncSourceText", 1],
  "class-declaration-explicit-ctor.js": ["asyncSourceText", 1],
  "class-declaration-implicit-ctor.js": ["asyncSourceText", 3],
  "class-expression-explicit-ctor.js": ["asyncSourceText", 1],
  "class-expression-implicit-ctor.js": ["asyncSourceText", 3],
  "function-declaration-non-simple-parameter-list.js": ["asyncSourceText", 1],
  "function-declaration.js": ["asyncSourceText", 1],
  "function-expression.js": ["asyncSourceText", 2],
  "generator-function-declaration.js": ["asyncSourceText", 1],
  "generator-function-expression.js": ["asyncSourceText", 2],
  "generator-method.js": ["asyncSourceText", 3],
  "getter-class-expression-static.js": ["asyncSourceText", 3],
  "getter-class-expression.js": ["asyncSourceText", 3],
  "getter-class-statement-static.js": ["asyncSourceText", 3],
  "getter-class-statement.js": ["asyncSourceText", 3],
  "getter-object.js": ["asyncSourceText", 3],
  "line-terminator-normalisation-CR-LF.js": ["asyncSourceText", 1],
  "line-terminator-normalisation-CR.js": ["asyncSourceText", 1],
  "line-terminator-normalisation-LF.js": ["asyncSourceText", 1],
  "method-class-expression-static.js": ["asyncSourceText", 3],
  "method-class-expression.js": ["asyncSourceText", 3],
  "method-class-statement-static.js": ["asyncSourceText", 3],
  "method-class-statement.js": ["asyncSourceText", 3],
  "method-computed-property-name.js": ["asyncSourceText", 2],
  "method-object.js": ["asyncSourceText", 1],
  "private-method-class-expression.js": ["asyncSourceText", 1],
  "private-method-class-statement.js": ["asyncSourceText", 1],
  "private-static-method-class-expression.js": ["asyncSourceText", 1],
  "private-static-method-class-statement.js": ["asyncSourceText", 1],
  "setter-class-expression-static.js": ["asyncSourceText", 3],
  "setter-class-expression.js": ["asyncSourceText", 3],
  "setter-class-statement-static.js": ["asyncSourceText", 3],
  "setter-class-statement.js": ["asyncSourceText", 3],
  "setter-object.js": ["asyncSourceText", 3],
  "unicode.js": ["asyncSourceText", 1],
};

function countFor(row,profile) {
  const key = row.path.slice(base.length);
  assert.equal(base + key,row.path,row.path);
  assert.ok(Object.hasOwn(cases,key),row.path);
  const [required,count] = cases[key];
  assert.equal(profile,required,row.path);
  return count;
}

export function asyncSourceTextMetadata(row,profile) {
  countFor(row,profile);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes],
    ["positive",null,[],["sloppy","strict"]],row.path);
  assert.deepEqual(row.includes,["nativeFunctionMatcher.js"],row.path);
  assert.deepEqual(row.harness,["assert.js","sta.js","nativeFunctionMatcher.js"],row.path);
}

export function monitorAsyncSourceText(ctx,row,profile) {
  const required = countFor(row,profile);
  const saved = ctx.assert.sameValue;
  assert.equal(typeof saved,"function",row.path);
  const events = [];
  const hook = new Proxy(saved,{
    apply(fn,receiver,args) {
      const attempt = {args,ok:false};
      events.push(attempt);
      const result = Reflect.apply(fn,receiver,args);
      attempt.ok = true;
      attempt.result = result;
      return result;
    }
  });
  ctx.assert.sameValue = hook;
  return completion => {
    const path = row.path;
    assert.equal(ctx.assert.sameValue,hook,path);
    ctx.assert.sameValue = saved;
    assert.equal(completion,undefined,path);
    assert.equal(events.length,required,path);
    for (const {args,ok,result} of events) {
      assert.equal(ok,true,path);
      assert.equal(result,undefined,path);
      assert.equal(args.length,2,path);
      const [actual,expected] = args;
      assert.equal(typeof actual,"string",path);
      assert.equal(typeof expected,"string",path);
      assert.equal(actual,expected,path);
      assert.ok(actual.length > 0,path);
    }
  };
}
