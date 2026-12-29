import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { pinned, select } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/Atomics/notify/bigint/non-shared-bufferdata-count-evaluation-throws.js",{"sha256":"948fed72317a6210c0ab8f5aca789843c2286a6f1c72a959ffdab1309e3bcb58","profile":"atomicWaitGate","probes":1,"op":"notify","big":true,"shared":false,"length":8,"blank":true,"calls":[{"args":["poisoned","0"],"expected":"Test262Error"}]}],
  ["test/built-ins/Atomics/notify/bigint/non-shared-bufferdata-index-evaluation-throws.js",{"sha256":"0b6cbcdf47e95b4e7d50985431bfb8b97eb18d5cc1db52924a00d83ebcdc4ddb","profile":"atomicWaitGate","probes":1,"op":"notify","big":true,"shared":false,"length":8,"blank":true,"calls":[{"args":["0","poisoned"],"expected":"Test262Error"}]}],
  ["test/built-ins/Atomics/notify/bigint/non-shared-bufferdata-returns-0.js",{"sha256":"c98a9d777e17da3caec89e3d8cf5d6b5c89ec210ca79b0bf78790a90eb604c59","profile":"atomicWaitGate","probes":1,"op":"notify","big":true,"shared":false,"length":8,"calls":[{"args":["0","0"],"expected":"zero"}]}],
  ["test/built-ins/Atomics/notify/count-symbol-throws.js",{"sha256":"399b7ed2c66fc8b3c366d91cd5833e6d00fc9832a360f4a0f1b65f881153c49c","profile":"atomicWaitGate","probes":1,"op":"notify","big":false,"shared":true,"length":4,"calls":[{"args":["0","Symbol()"],"expected":"TypeError"}]}],
  ["test/built-ins/Atomics/notify/count-tointeger-throws-then-wake-throws.js",{"sha256":"44478b8335bcca076c7103adfa5994d4f4e32c59c2b43652b91d841d42badaec","profile":"atomicWaitGate","probes":1,"op":"notify","big":false,"shared":true,"length":4,"calls":[{"args":["0","poisoned"],"expected":"Test262Error"}]}],
  ["test/built-ins/Atomics/notify/negative-index-throws.js",{"sha256":"d5b0359afba81636779451824a167f2687847dcb5306c81ff8e1f9d544503b07","profile":"atomicWaitGate","probes":4,"op":"notify","big":false,"shared":true,"length":4,"calls":[{"args":["-Infinity","poisoned"],"expected":"RangeError"},{"args":["-7.999","poisoned"],"expected":"RangeError"},{"args":["-1","poisoned"],"expected":"RangeError"},{"args":["-300","poisoned"],"expected":"RangeError"}]}],
  ["test/built-ins/Atomics/notify/non-shared-bufferdata-count-evaluation-throws.js",{"sha256":"b898981038719b957d634c000fc84fdb1251ccd2e2e545d15f5f2a3f66938f39","profile":"atomicWaitGate","probes":1,"op":"notify","big":false,"shared":false,"length":4,"blank":true,"calls":[{"args":["0","poisoned"],"expected":"Test262Error"}]}],
  ["test/built-ins/Atomics/notify/non-shared-bufferdata-index-evaluation-throws.js",{"sha256":"9b6e101c23e5b1158df33be1bfe528fef893197a2eebd74f80e3de570dceaf68","profile":"atomicWaitGate","probes":1,"op":"notify","big":false,"shared":false,"length":4,"blank":true,"calls":[{"args":["poisoned","0"],"expected":"Test262Error"}]}],
  ["test/built-ins/Atomics/notify/non-shared-bufferdata-returns-0.js",{"sha256":"6fee758f579e7a2362837937bcfbed32a2ae9fdc2b346943bbaf2b048c003c62","profile":"atomicWaitGate","probes":2,"op":"notify","big":false,"shared":false,"length":4,"calls":[{"args":["0","0"],"expected":"zero"},{"args":["0","1"],"expected":"zero"}]}],
  ["test/built-ins/Atomics/notify/out-of-range-index-throws.js",{"sha256":"d7978d9f445bb6e041d160289b59bee086134d6a612f2601521727f6881a1de3","profile":"atomicWaitGate","probes":3,"op":"notify","big":false,"shared":true,"length":4,"calls":[{"args":["Infinity","poisoned"],"expected":"RangeError"},{"args":["4","poisoned"],"expected":"RangeError"},{"args":["200","poisoned"],"expected":"RangeError"}]}],
  ["test/built-ins/Atomics/notify/symbol-for-index-throws.js",{"sha256":"332694bccd2a1700914d71522f785e197b1a553521a70c38a00e3ac5199a285b","profile":"atomicWaitGate","probes":4,"op":"notify","big":false,"shared":true,"length":4,"calls":[{"args":["poisonedValueOf","poisonedValueOf"],"expected":"Test262Error"},{"args":["poisonedToPrimitive","poisonedToPrimitive"],"expected":"Test262Error"},{"args":["Symbol(\"foo\")","poisonedValueOf"],"expected":"TypeError"},{"args":["Symbol(\"foo\")","poisonedToPrimitive"],"expected":"TypeError"}]}],
  ["test/built-ins/Atomics/wait/bigint/negative-index-throws.js",{"sha256":"adcc4c92d19de651405b089d913b642ea5332549efcba75889464f166f2ed4f5","profile":"atomicWaitGate","probes":4,"op":"wait","big":true,"shared":true,"length":8,"calls":[{"args":["-Infinity","poisoned","poisoned"],"expected":"RangeError"},{"args":["-7.999","poisoned","poisoned"],"expected":"RangeError"},{"args":["-1","poisoned","poisoned"],"expected":"RangeError"},{"args":["-300","poisoned","poisoned"],"expected":"RangeError"}]}],
  ["test/built-ins/Atomics/wait/bigint/non-shared-bufferdata-throws.js",{"sha256":"278b8e916f4f73e591d78cfa9f9b3cc89bea58ad23a786c8a18628fe29557b25","profile":"atomicWaitGate","probes":2,"op":"wait","big":true,"shared":false,"length":1,"calls":[{"args":["0","0n","0"],"expected":"TypeError"},{"args":["poisoned","poisoned","poisoned"],"expected":"TypeError"}]}],
  ["test/built-ins/Atomics/wait/bigint/out-of-range-index-throws.js",{"sha256":"e670d9c45d321b96f680f042d66914d32c0b74ec4e30c31162e274b4860f87a0","profile":"atomicWaitGate","probes":3,"op":"wait","big":true,"shared":true,"length":4,"calls":[{"args":["Infinity","poisoned","poisoned"],"expected":"RangeError"},{"args":["8","poisoned","poisoned"],"expected":"RangeError"},{"args":["200","poisoned","poisoned"],"expected":"RangeError"}]}],
  ["test/built-ins/Atomics/wait/negative-index-throws.js",{"sha256":"9e81736518ad194dd6c3d82c1a0c85e66ce99b7d5576de5d4785d0f60777e4fe","profile":"atomicWaitGate","probes":4,"op":"wait","big":false,"shared":true,"length":4,"calls":[{"args":["-Infinity","poisoned","poisoned"],"expected":"RangeError"},{"args":["-7.999","poisoned","poisoned"],"expected":"RangeError"},{"args":["-1","poisoned","poisoned"],"expected":"RangeError"},{"args":["-300","poisoned","poisoned"],"expected":"RangeError"}]}],
  ["test/built-ins/Atomics/wait/non-shared-bufferdata-throws.js",{"sha256":"ac5b3039eedaea4711e936e2c196a87364678da21fbb6ffcda0919dbc155312d","profile":"atomicWaitGate","probes":2,"op":"wait","big":false,"shared":false,"length":4,"calls":[{"args":["0","0","0"],"expected":"TypeError"},{"args":["poisoned","poisoned","poisoned"],"expected":"TypeError"}]}],
  ["test/built-ins/Atomics/wait/out-of-range-index-throws.js",{"sha256":"aa850aed5e7546cede6802a166a207549cfe30592be036581b7a27d467f91c86","profile":"atomicWaitGate","probes":4,"op":"wait","big":false,"shared":true,"length":4,"calls":[{"args":["Infinity","poisoned","poisoned"],"expected":"RangeError"},{"args":["-1","poisoned","poisoned"],"expected":"RangeError"},{"args":["4","poisoned","poisoned"],"expected":"RangeError"},{"args":["200","poisoned","poisoned"],"expected":"RangeError"}]}],
  ["test/built-ins/Atomics/wait/poisoned-object-for-timeout-throws.js",{"sha256":"eaf5652da55158b656ced2ea3d24c22eca4a4bbf656b3390b54bdbad9c73e9b2","profile":"atomicWaitGate","probes":2,"op":"wait","big":false,"shared":true,"length":4,"calls":[{"args":["0","0","poisonedValueOf"],"expected":"Test262Error"},{"args":["0","0","poisonedToPrimitive"],"expected":"Test262Error"}]}],
  ["test/built-ins/Atomics/wait/symbol-for-index-throws.js",{"sha256":"85b9c83c36c49178ecf619a2341f1915895b376b8285c92a235e92b0847a42de","profile":"atomicWaitGate","probes":4,"op":"wait","big":false,"shared":true,"length":4,"primitiveMessage":"should not evaluate this code","calls":[{"args":["poisonedValueOf","poisonedValueOf","poisonedValueOf"],"expected":"Test262Error"},{"args":["poisonedToPrimitive","poisonedToPrimitive","poisonedToPrimitive"],"expected":"Test262Error"},{"args":["Symbol(\"foo\")","poisonedValueOf","poisonedValueOf"],"expected":"TypeError"},{"args":["Symbol(\"foo\")","poisonedToPrimitive","poisonedToPrimitive"],"expected":"TypeError"}]}],
  ["test/built-ins/Atomics/wait/symbol-for-timeout-throws.js",{"sha256":"82d4a439121456a551291615b151c24d61f0f33337c14f57b1a0580317b71765","profile":"atomicWaitGate","probes":4,"op":"wait","big":false,"shared":true,"length":256,"calls":[{"args":["0","0","poisonedValueOf"],"expected":"Test262Error"},{"args":["0","0","poisonedToPrimitive"],"expected":"Test262Error"},{"args":["0","0","Symbol(\"foo\")"],"expected":"TypeError"},{"args":["0","0","Symbol(\"foo\")"],"expected":"TypeError"}]}],
  ["test/built-ins/Atomics/wait/symbol-for-value-throws.js",{"sha256":"6db102601a75ee34cc7182df76bc59ce21532d58170c0d45a8984f0bab24f75e","profile":"atomicWaitGate","probes":4,"op":"wait","big":false,"shared":true,"length":4,"calls":[{"args":["0","poisonedValueOf","poisonedValueOf"],"expected":"Test262Error"},{"args":["0","poisonedToPrimitive","poisonedToPrimitive"],"expected":"Test262Error"},{"args":["0","Symbol(\"foo\")","poisonedValueOf"],"expected":"TypeError"},{"args":["0","Symbol(\"foo\")","poisonedToPrimitive"],"expected":"TypeError"}]}],
  ["test/built-ins/Atomics/waitAsync/bigint/negative-index-throws.js",{"sha256":"9a57f0de3735d008c9a5faab6e1175333849e49cf31c3053ce88256e707995e0","profile":"atomicWaitGate","probes":5,"op":"waitAsync","big":true,"shared":true,"length":4,"calls":[{"args":["-Infinity","poisoned","poisoned"],"expected":"RangeError"},{"args":["-7.999","poisoned","poisoned"],"expected":"RangeError"},{"args":["-1","poisoned","poisoned"],"expected":"RangeError"},{"args":["-300","poisoned","poisoned"],"expected":"RangeError"}]}],
  ["test/built-ins/Atomics/waitAsync/bigint/non-shared-bufferdata-throws.js",{"sha256":"5193e5dabc5887b12e13ca84180a3dedb73b90d048f02d8f1cfd14e960476356","profile":"atomicWaitGate","probes":3,"op":"waitAsync","big":true,"shared":false,"length":4,"calls":[{"args":["0","0n","0"],"expected":"TypeError"},{"args":["poisoned","poisoned","poisoned"],"expected":"TypeError"}]}],
  ["test/built-ins/Atomics/waitAsync/bigint/out-of-range-index-throws.js",{"sha256":"61d0d2ffdff9fdb37ea42a48f78e79f85c23a413b70e26e412ce300a66eda63b","profile":"atomicWaitGate","probes":5,"op":"waitAsync","big":true,"shared":true,"length":4,"calls":[{"args":["Infinity","poisoned","poisoned"],"expected":"RangeError"},{"args":["-1","poisoned","poisoned"],"expected":"RangeError"},{"args":["4","poisoned","poisoned"],"expected":"RangeError"},{"args":["200","poisoned","poisoned"],"expected":"RangeError"}]}],
  ["test/built-ins/Atomics/waitAsync/bigint/poisoned-object-for-timeout-throws.js",{"sha256":"38097c0513e5776983c0f3357683fedfdc4ec5327c9aa353af890213802a999f","profile":"atomicWaitGate","probes":3,"op":"waitAsync","big":true,"shared":true,"length":4,"calls":[{"args":["0","0n","poisonedValueOf"],"expected":"Test262Error"},{"args":["0","0n","poisonedToPrimitive"],"expected":"Test262Error"}]}],
  ["test/built-ins/Atomics/waitAsync/bigint/symbol-for-index-throws.js",{"sha256":"8364b21ed423d9abe8737d6ecf3eb74fa508b071c72e603ad2c96c7cdf771ce7","profile":"atomicWaitGate","probes":5,"op":"waitAsync","big":true,"shared":true,"length":4,"primitiveMessage":"should not evaluate this code","calls":[{"args":["poisonedValueOf","poisonedValueOf","poisonedValueOf"],"expected":"Test262Error"},{"args":["poisonedToPrimitive","poisonedToPrimitive","poisonedToPrimitive"],"expected":"Test262Error"},{"args":["Symbol(\"1\")","poisonedValueOf","poisonedValueOf"],"expected":"TypeError"},{"args":["Symbol(\"2\")","poisonedToPrimitive","poisonedToPrimitive"],"expected":"TypeError"}]}],
  ["test/built-ins/Atomics/waitAsync/bigint/symbol-for-timeout-throws.js",{"sha256":"f21fbf1b40debe05a65bcc4718f1506ccc7097ddf0cfde9755b018125b1e5a84","profile":"atomicWaitGate","probes":5,"op":"waitAsync","big":true,"shared":true,"length":4,"calls":[{"args":["0","0n","poisonedValueOf"],"expected":"Test262Error"},{"args":["0","0n","poisonedToPrimitive"],"expected":"Test262Error"},{"args":["0","0n","Symbol(\"foo\")"],"expected":"TypeError"},{"args":["0","0n","Symbol(\"foo\")"],"expected":"TypeError"}]}],
  ["test/built-ins/Atomics/waitAsync/bigint/symbol-for-value-throws.js",{"sha256":"c2535595e65317955b8301d4170833c289b8c060f08f9bcbc7eacea9700c1ca1","profile":"atomicWaitGate","probes":5,"op":"waitAsync","big":true,"shared":true,"length":4,"calls":[{"args":["0","poisonedValueOf","poisonedValueOf"],"expected":"Test262Error"},{"args":["0","poisonedToPrimitive","poisonedToPrimitive"],"expected":"Test262Error"},{"args":["0","Symbol(\"foo\")","poisonedValueOf"],"expected":"TypeError"},{"args":["0","Symbol(\"foo\")","poisonedToPrimitive"],"expected":"TypeError"}]}],
  ["test/built-ins/Atomics/waitAsync/negative-index-throws.js",{"sha256":"780fa84f4c0cdb41aaeb3c8ae5f25e2b1f5465321eb573ba64709d3537f65dce","profile":"atomicWaitGate","probes":5,"op":"waitAsync","big":false,"shared":true,"length":4,"calls":[{"args":["-Infinity","poisoned","poisoned"],"expected":"RangeError"},{"args":["-7.999","poisoned","poisoned"],"expected":"RangeError"},{"args":["-1","poisoned","poisoned"],"expected":"RangeError"},{"args":["-300","poisoned","poisoned"],"expected":"RangeError"}]}],
  ["test/built-ins/Atomics/waitAsync/non-shared-bufferdata-throws.js",{"sha256":"7a61cadc34b83336f84177578d3cd84afa561d8d51ff8b14b0d7474e886ebce8","profile":"atomicWaitGate","probes":3,"op":"waitAsync","big":false,"shared":false,"length":4,"calls":[{"args":["0","0","0"],"expected":"TypeError"},{"args":["poisoned","poisoned","poisoned"],"expected":"TypeError"}]}],
  ["test/built-ins/Atomics/waitAsync/out-of-range-index-throws.js",{"sha256":"8dd57eca70c9298ba72cabb1253fb15ee1c0614618c48dec98516bdebae228ac","profile":"atomicWaitGate","probes":5,"op":"waitAsync","big":false,"shared":true,"length":4,"calls":[{"args":["Infinity","poisoned","poisoned"],"expected":"RangeError"},{"args":["-1","poisoned","poisoned"],"expected":"RangeError"},{"args":["4","poisoned","poisoned"],"expected":"RangeError"},{"args":["200","poisoned","poisoned"],"expected":"RangeError"}]}],
  ["test/built-ins/Atomics/waitAsync/poisoned-object-for-timeout-throws.js",{"sha256":"41eff968b68487ededfbc0a33253d4368d52622e9d7489b54fad4ef605c0b9ca","profile":"atomicWaitGate","probes":3,"op":"waitAsync","big":false,"shared":true,"length":4,"calls":[{"args":["0","0","poisonedValueOf"],"expected":"Test262Error"},{"args":["0","0","poisonedToPrimitive"],"expected":"Test262Error"}]}],
  ["test/built-ins/Atomics/waitAsync/symbol-for-index-throws.js",{"sha256":"f4ee325fc843df6d377140c10d7a9d8ee9d5d804e01076051fe94d777abe3dd8","profile":"atomicWaitGate","probes":5,"op":"waitAsync","big":false,"shared":true,"length":4,"primitiveMessage":"should not evaluate this code","calls":[{"args":["poisonedValueOf","poisonedValueOf","poisonedValueOf"],"expected":"Test262Error"},{"args":["poisonedToPrimitive","poisonedToPrimitive","poisonedToPrimitive"],"expected":"Test262Error"},{"args":["Symbol(\"1\")","poisonedValueOf","poisonedValueOf"],"expected":"TypeError"},{"args":["Symbol(\"2\")","poisonedToPrimitive","poisonedToPrimitive"],"expected":"TypeError"}]}],
  ["test/built-ins/Atomics/waitAsync/symbol-for-timeout-throws.js",{"sha256":"1a2b4224a2f6998461290b51b0889fd7b4ca63cce417e312e80d40eae391da60","profile":"atomicWaitGate","probes":5,"op":"waitAsync","big":false,"shared":true,"length":4,"calls":[{"args":["0","0","poisonedValueOf"],"expected":"Test262Error"},{"args":["0","0","poisonedToPrimitive"],"expected":"Test262Error"},{"args":["0","0","Symbol(\"foo\")"],"expected":"TypeError"},{"args":["0","0","Symbol(\"foo\")"],"expected":"TypeError"}]}],
  ["test/built-ins/Atomics/waitAsync/symbol-for-value-throws.js",{"sha256":"6a44fb551548e4b077f7ad7e9a7a8b65d30035af928c0c65c49da369ae1ed47b","profile":"atomicWaitGate","probes":5,"op":"waitAsync","big":false,"shared":true,"length":4,"calls":[{"args":["0","poisonedValueOf","poisonedValueOf"],"expected":"Test262Error"},{"args":["0","poisonedToPrimitive","poisonedToPrimitive"],"expected":"Test262Error"},{"args":["0","Symbol(\"foo\")","poisonedValueOf"],"expected":"TypeError"},{"args":["0","Symbol(\"foo\")","poisonedToPrimitive"],"expected":"TypeError"}]}],
]);

const profiles = new Map([
  ["atomicWaitGate",{flags:[],modes:["sloppy","strict"]}]
]);
export const { verifyEval, permitsEval, requireSource, trace } = pinned(cases,profiles);

function label(spec,call) {
  const receiver = spec.big ? "i64a" : "i32a";
  const invocation = "Atomics."+spec.op+"("+receiver+", "+call.args.join(", ")+")";
  if (call.expected === "zero") return [invocation+" returns 0"];
  if (spec.op === "waitAsync") return [
    "`"+invocation+"` throws a "+call.expected+" exception"
  ];
  return [];
}

function isObject(arg) {
  return ["poisoned","poisonedValueOf","poisonedToPrimitive"].includes(arg);
}

// Only the second execution instruments conversion. Preserve all original
// aliases before attaching a separate observer to each argument position.
function traced(ctx,path,spec) {
  const {op,big,shared,length,calls} = spec;
  const intrinsic = ctx.Atomics;
  const typed = big ? ctx.BigInt64Array : ctx.Int32Array;
  const block = shared ? ctx.SharedArrayBuffer : ctx.ArrayBuffer;
  const {Uint8Array:Bytes} = ctx;
  const hooks = new Map(), symbols = new Set();
  const errors = {TypeError:ctx.TypeError,RangeError:ctx.RangeError,Test262Error:ctx.Test262Error};
  let cursor=0, view, buffer;

  function check() {
    assert.equal(Object.getPrototypeOf(view),typed.prototype,path);
    assert.equal(Object.getPrototypeOf(buffer),block.prototype,path);
    assert.equal(view.buffer,buffer,path);
    assert.equal(view.byteOffset,0,path);
    assert.equal(view.length,length,path);
    assert.equal(buffer.byteLength,length*typed.BYTES_PER_ELEMENT,path);
    assert.equal(shared ? buffer.growable : buffer.resizable,false,path);
    for (const byte of new Bytes(buffer)) assert.equal(byte,0,path);
  }

  function primitive(value,spelling) {
    if (spelling.startsWith("Symbol(")) {
      const description = spelling === "Symbol()" ? undefined : spelling.slice(8,-2);
      assert.equal(typeof value,"symbol",path);
      assert.equal(value.description,description,path);
      assert.equal(symbols.has(value),false,path);
      symbols.add(value);
    } else {
      assert.equal(value,spelling === "0n" ? 0n : Number(spelling),path);
    }
  }

  intrinsic[op] = new Proxy(intrinsic[op],{
    apply(fn,self,args) {
      const call = calls[cursor++];
      assert.ok(call,path);
      assert.equal(self,intrinsic,path);
      assert.equal(args.length,call.args.length+1,path);
      if (!view) { view=args[0]; buffer=view.buffer; }
      assert.equal(args[0],view,path);
      check();
      const expectHook = call.expected === "Test262Error" ? call.args.findIndex(isObject) : -1;
      const actual = [], wanted = [];
      let thrown;
      for (let i=0;i<call.args.length;i++) {
        const spelling = call.args[i], value=args[i+1];
        if (!isObject(spelling)) { primitive(value,spelling); continue; }
        if (hooks.has(spelling)) assert.equal(hooks.get(spelling),value,path);
        else {
          for (const seen of hooks.values()) assert.notEqual(seen,value,path);
          hooks.set(spelling,value);
        }
        const exotic = spelling === "poisonedToPrimitive";
        const key = exotic ? Symbol.toPrimitive : "valueOf";
        assert.deepEqual(Reflect.ownKeys(value),[key],path);
        const own = Object.getOwnPropertyDescriptor(value,key);
        assert.equal(typeof own.value,"function",path);
        if (i === expectHook) {
          wanted.push([i,"@@toPrimitive"]);
          if (!exotic) wanted.push([i,"valueOf"]);
          wanted.push([i,"call"]);
        }
        const proxy = new Proxy(value,{
          get(target,name,receiver) {
            assert.equal(receiver,proxy,path);
            actual.push([i,name === Symbol.toPrimitive ? "@@toPrimitive" : name]);
            if (!exotic && name === Symbol.toPrimitive) {
              assert.equal(Reflect.get(target,name,receiver),undefined,path);
              return undefined;
            }
            assert.equal(name,key,path);
            return new Proxy(own.value,{
              apply(hook,that,argv) {
                assert.equal(that,proxy,path);
                assert.deepEqual([...argv],exotic ? ["number"] : [],path);
                actual.push([i,"call"]);
                try { Reflect.apply(hook,value,argv); }
                catch (error) {
                  assert.equal(Object.getPrototypeOf(error),errors.Test262Error.prototype,path);
                  const reason = exotic ? (spec.primitiveMessage ?? "passing a poisoned object using @@ToPrimitive") :
                    spec.blank ? "" : "should not evaluate this code";
                  assert.equal(error.message,reason,path);
                  thrown=error;
                  throw error;
                }
                assert.fail("throwing hook returned normally in "+path);
              }
            });
          }
        });
        args[i+1]=proxy;
      }
      let value, abrupt;
      try { value=Reflect.apply(fn,self,args); }
      catch (e) { abrupt=e; }
      assert.deepEqual(actual,wanted,path);
      check();
      if (call.expected === "zero") {
        assert.equal(abrupt,undefined,path);
        assert.equal(value,0,path);
        return value;
      }
      assert.ok(abrupt,path);
      assert.equal(Object.getPrototypeOf(abrupt),errors[call.expected].prototype,path);
      assert.equal(abrupt.constructor,errors[call.expected],path);
      if (call.expected === "Test262Error") assert.equal(abrupt,thrown,path);
      else assert.equal(thrown,undefined,path);
      throw abrupt;
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(cursor,calls.length,path);
    check();
  };
}

function monitor(ctx,row,mode,spec,source) {
  const {path} = row;
  requireSource(row,spec,source);
  const errors = {TypeError:ctx.TypeError,RangeError:ctx.RangeError,Test262Error:ctx.Test262Error};
  const checks = literalProbes(ctx,path);
  return result => {
    assert.equal(result,undefined,path);
    if (spec.op === "waitAsync")
      checks.same("function",'The value of `typeof Atomics.waitAsync` is "function"');
    for (const call of spec.calls) {
      const message = label(spec,call);
      if (call.expected === "zero") checks.same(0,...message);
      else checks.throws(errors[call.expected],...message);
    }
    checks.finish(spec.probes);
    trace(row,mode,spec,source,fresh => traced(fresh,path,spec));
  };
}

export const atomicWaitGate = makeObserver(select(cases,"atomicWaitGate"),monitor);
