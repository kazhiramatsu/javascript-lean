// Dedicated second-realm observation. The caller runs an unmodified realm first.
import assert from "node:assert/strict";

const paths = /^test\/intl402\/ListFormat\/prototype\/(format|formatToParts)\/iterable(?:-(getiterator-throw|invalid|iteratorclose|iteratorstep-throw|iteratorvalue-throw|undefined))?\.js$/;

function observeArguments(ctx,input,kind,invoke,path) {
  const trace = [], restore = [], objects = new Set();
  let thrown, observed, suppressed;
  function hook(object,key,mode,enter) {
    const slot = Object.getOwnPropertyDescriptor(object,key);
    assert.equal(typeof slot?.[mode],"function",path);
    const wrapped = new Proxy(slot[mode],{
      apply(fn,self,args) {
        try {
          assert.equal(self,object,path);
          assert.equal(args.length,0,path);
          return enter(() => Reflect.apply(fn,self,args));
        } catch (error) {
          if (error?.constructor === ctx.CustomError) thrown = error;
          else suppressed = error;
          throw error;
        }
      },
    });
    Object.defineProperty(object,key,{...slot,[mode]:wrapped});
    restore.push(() => Object.defineProperty(object,key,slot));
  }
  const acquire = kind === "getiterator-throw";
  const invalid = kind === "invalid" || kind === "iteratorclose";
  if (kind !== "undefined") {
    assert.equal(Object.getPrototypeOf(input),ctx.Object.prototype,path);
    hook(input,ctx.Symbol.iterator,"value",call => {
      trace.push("iterator");
      const result = call();
      assert.equal(result,input,path);
      return result;
    });
    if (!acquire) {
      assert.equal(input.count,0,path);
      assert.equal(Object.hasOwn(input,"return"),kind === "iteratorclose",path);
      hook(input,"next","value",call => {
        const number = input.count + 1;
        trace.push("next:" + number);
        const result = call();
        assert.equal(input.count,number,path);
        assert.equal(Object.getPrototypeOf(result),ctx.Object.prototype,path);
        assert.ok(!objects.has(result),path);
        objects.add(result);
        assert.equal(result.done,number === 4,path);
        if (number === 4) assert.equal(Object.hasOwn(result,"value"),false,path);
        else if (number === 3 && kind === "iteratorvalue-throw") {
          hook(result,"value","get",get => {
            trace.push("get:value");
            return get();
          });
        } else {
          assert.equal(Object.getOwnPropertyDescriptor(result,"value").value,
            number === 3 && invalid ? 3 : String(number),path);
        }
        return result;
      });
    }
    if (kind === "iteratorclose") {
      hook(input,"return","value",call => {
        trace.push("return");
        assert.equal(input.count,3,path);
        assert.equal(input.returnIsCalled,false,path);
        const result = call();
        assert.equal(result,undefined,path);
        assert.equal(input.returnIsCalled,true,path);
        return result;
      });
    }
  } else {
    assert.equal(input,undefined,path);
  }

  try {
    let result;
    try { result = invoke(); } catch (error) { observed = error; }
    if (suppressed) throw suppressed;
    const expected = kind === "undefined" ? [] : ["iterator"];
    if (kind !== "undefined" && !acquire) {
      expected.push("next:1","next:2","next:3");
      if (kind === "iteratorvalue-throw") expected.push("get:value");
      if (kind === "iteratorclose") expected.push("return");
      if (kind === "success") expected.push("next:4");
      assert.equal(input.count,kind === "success" ? 4 : 3,path);
    }
    assert.deepEqual(trace,expected,path);
    if (invalid) {
      assert.equal(Object.getPrototypeOf(observed),ctx.TypeError.prototype,path);
      throw observed;
    }
    if (kind.endsWith("-throw")) {
      assert.ok(thrown,path);
      assert.equal(observed,thrown,path);
      assert.equal(Object.getPrototypeOf(observed),ctx.CustomError.prototype,path);
      throw observed;
    }
    assert.equal(observed,undefined,path);
    return result;
  } finally {
    for (const put of restore.reverse()) put();
  }
}

function output(ctx,method,kind,result,path) {
  if (method === "format") {
    assert.equal(typeof result,"string",path);
    if (kind === "undefined") assert.equal(result,"",path);
    return;
  }
  assert.equal(Object.getPrototypeOf(result),ctx.Array.prototype,path);
  assert.ok(Array.isArray(result),path);
  if (kind === "undefined") assert.equal(result.length,0,path);
  assert.ok(result.length <= 12,path);
  const values = [], records = new Set();
  for (const part of result) {
    assert.equal(Object.getPrototypeOf(part),ctx.Object.prototype,path);
    assert.ok(!records.has(part),path);
    records.add(part);
    assert.deepEqual(Reflect.ownKeys(part),["type","value"],path);
    assert.equal(typeof part.value,"string",path);
    if (part.type === "element") values.push(part.value);
    else assert.equal(part.type,"literal",path);
  }
  assert.deepEqual(values.sort(),kind === "undefined" ? [] : ["1","2","3"],path);
}

export function traceIntlIterable(ctx,script,path) {
  const [,method,kind = "success"] = path.match(paths) ?? [];
  assert.ok(method,path);
  const proto = ctx.Intl.ListFormat.prototype;
  const slot = Object.getOwnPropertyDescriptor(proto,method);
  let calls = 0;
  const value = new Proxy(slot.value,{
    apply(fn,self,args) {
      assert.equal(++calls,1,path);
      assert.equal(Object.getPrototypeOf(self),proto,path);
      assert.equal(args.length,1,path);
      const result = observeArguments(ctx,args[0],kind,() => Reflect.apply(fn,self,args),path);
      output(ctx,method,kind,result,path);
      return result;
    },
  });
  Object.defineProperty(proto,method,{...slot,value});
  try {
    assert.equal(script.runInContext(ctx,{timeout:1500}),undefined,path);
    assert.equal(calls,1,path);
  } finally {
    Object.defineProperty(proto,method,slot);
  }
}
