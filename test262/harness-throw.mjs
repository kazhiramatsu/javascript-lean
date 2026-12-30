import assert from "node:assert/strict";
import { types } from "node:util";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";
import { requireAsyncReport } from "./harness-done.mjs";

const cases = new Map([
  ["test/harness/asyncHelpers-throwsAsync-custom-typeerror.js",{"sha256":"2123c046c436367f805c3b396928194d5334a5ec194dddf0dd85631a04931bf4","kind":"shadow","probes":7,"profile":"asyncHarnessThrow"}],
  ["test/harness/asyncHelpers-throwsAsync-custom.js",{"sha256":"d3f4d78bb9e44469374469a26bed925ce1fd4c03485b21d35e57efc2ee3d0756","kind":"custom","probes":1,"profile":"asyncHarnessThrow"}],
  ["test/harness/asyncHelpers-throwsAsync-func-throws-sync.js",{"sha256":"5ee038995ca1bfce484684e157fbe904dca6c2032ccdb99ff2e850b802ba91f8","kind":"sync","probes":12,"profile":"asyncHarnessThrow"}],
  ["test/harness/asyncHelpers-throwsAsync-incorrect-ctor.js",{"sha256":"aaee56039cea8cd9fcb3773f40999ea289c593165b73ed39f3951c1154218aa9","kind":"wrong","probes":3,"profile":"asyncHarnessThrow"}],
  ["test/harness/asyncHelpers-throwsAsync-invalid-func.js",{"sha256":"59e9082e45393c147435f0499c960ccab257c4c37b1d64a364e69fb8fbe6120f","kind":"invalid","probes":48,"profile":"asyncHarnessThrow"}],
  ["test/harness/asyncHelpers-throwsAsync-native.js",{"sha256":"a9f3b4c95761afbbfa4806141a20d59721133c3a72fdd529231f529792e9df7d","kind":"native","probes":7,"profile":"asyncHarnessThrow"}],
  ["test/harness/asyncHelpers-throwsAsync-no-arg.js",{"sha256":"e41a9652b1258561cd74be2ae20ef124930c50993bcb0cc5651b3b9aa87e4391","kind":"missing","probes":3,"profile":"asyncHarnessThrow"}],
  ["test/harness/asyncHelpers-throwsAsync-no-error.js",{"sha256":"f951894ad493c31631a464a197d1fae9d311ab0a3a3dbb30d8bd3ac992fcbe9e","kind":"fulfilled","probes":3,"profile":"asyncHarnessThrow"}],
  ["test/harness/asyncHelpers-throwsAsync-null.js",{"sha256":"e743c003b5bd4befb6c7dc4834afa2c900a8a41c854496b98a00b57865555348","kind":"null","probes":3,"profile":"asyncHarnessThrow"}],
  ["test/harness/asyncHelpers-throwsAsync-primitive.js",{"sha256":"b3d9bc5704b79f83324ea0e64cfd693ecdf3792ddb9dbc75ee1d8a1801ceb75b","kind":"primitive","probes":3,"profile":"asyncHarnessThrow"}],
  ["test/harness/asyncHelpers-throwsAsync-resolved-error.js",{"sha256":"529be94c754a24bdd98c6408d83148c5ad657df7a8642407143d414a5b384c3f","kind":"resolved","probes":3,"profile":"asyncHarnessThrow"}],
  ["test/harness/asyncHelpers-throwsAsync-same-realm.js",{"sha256":"d7f003ca23ddf12756f1cfcf066f2adbf15591871a42a1ad6bb14a962604d459","kind":"foreign","probes":3,"profile":"asyncHarnessThrowRealm"}],
  ["test/harness/asyncHelpers-throwsAsync-single-arg.js",{"sha256":"358258714fb0e67e433c48bc92384282972eb3365a06b28fe8f5d5e594a18ee4","kind":"single","probes":3,"profile":"asyncHarnessThrow"}],
]);


export const harnessThrowProfile = path => cases.get(path)?.profile;

export function harnessThrowMetadata(row,profile,source,harness) {
  if (profile !== "asyncHarnessThrow" && profile !== "asyncHarnessThrowRealm") return null;
  const plan = cases.get(row.path);
  assert.equal(plan?.profile, profile, row.path);
  assert.equal(row.sha256, plan.sha256, row.path);
  assert.equal(sha256(source), plan.sha256, row.path);
  assert.deepEqual(row.flags, ["async"], row.path);
  assert.deepEqual(row.modes, ["sloppy","strict"], row.path);
  assert.deepEqual(row.features, [], row.path);
  assert.deepEqual(row.includes,["asyncHelpers.js"],row.path);
  requireAsyncReport(harness);
  return plan;
}

// Both runs expose exactly one realm creation and only for the approved
// cross-realm Script. The fresh global has no harness, eval or WASM.
export function throwRealm(ctx,path) {
  assert.equal(harnessThrowProfile(path),"asyncHarnessThrowRealm",path);
  assert.ok(!("$262" in ctx),path);
  let foreign, count = 0;
  const local = new Script("TypeError").runInContext(ctx,{timeout:1000});
  Object.defineProperty(ctx,"$262",{value:Object.freeze({
    createRealm() {
      assert.equal(++count,1,path);
      const realm = scriptContext({codeGeneration:{strings:false,wasm:false}});
      const global = new Script("globalThis").runInContext(realm,{timeout:1000});
      foreign = global.TypeError;
      assert.equal(typeof foreign,"function",path);
      assert.notEqual(foreign,local,path);
      assert.equal(foreign.name,local.name,path);
      return Object.freeze({global});
    }
  })});
  return () => {
    assert.equal(count,1,path);
    return foreign;
  };
}

// The canonical pass never wraps throwsAsync. In the inspection pass, all
// continuations are created in the Script realm and run in its checkpoint.
const trace = new Script(`
  (() => {
    const history = [], observations = [], then = Promise.prototype.then;
    const watch = (v,record,field) => {
      if (v instanceof Promise) Reflect.apply(then,v,
        [x => { record[field] = [true,x]; }, e => { record[field] = [false,e]; }]);
    };
    assert.throwsAsync = new Proxy(assert.throwsAsync,{
      apply(target,self,args) {
        const index = observations.length;
        const record = {args, calls:0};
        observations.push(record);
        history.push(index);
        const supplied = [...args];
        if (typeof args[1] === "function") {
          supplied[1] = new Proxy(args[1],{
            apply(cb,receiver,values) {
              record.calls++;
              try {
                const v = Reflect.apply(cb,receiver,values);
                record.value = v;
                watch(v,record,"inner");
                return v;
              } catch (e) {
                record.abrupt = e;
                throw e;
              }
            }
          });
        } else watch(args[1],record,"input");
        const result = Reflect.apply(target,self,supplied);
        record.promise = result;
        Reflect.apply(then,result,[
          x => { record.out = [true,x]; history.push(~index); },
          e => { record.out = [false,e]; history.push(~index); }
        ]);
        return result;
      }
    });
    return {history,observations,Promise,Error,TypeError,Test262Error,
      native:[Error,EvalError,RangeError,ReferenceError,SyntaxError,TypeError,URIError]};
  })()
`, {filename:"harness-throws-trace.js"});

const badCtor = "assert.throwsAsync called with an argument that is not an error constructor";
const badFunc = "assert.throwsAsync called with an argument that is not a function";
const detail = (ctor,msg) => "Expected a " + ctor + " to be thrown asynchronously but " + msg;
const collision = detail("TypeError","got a different error constructor with the same name");
const failure = (kind,i) => {
  switch (kind) {
    case "shadow": return i ? collision : undefined;
    case "foreign": return collision;
    case "wrong": return detail("Error","got a TypeError");
    case "fulfilled": return detail("Error","no exception was thrown at all");
    case "primitive": case "null": return detail("Error","thrown value was not an object");
    case "missing": return badCtor;
    case "single": case "resolved": return badFunc;
    case "invalid": return i < 6 ? badFunc : detail("Test262Error","result was not a thenable");
    case "sync": return detail("Test262Error",i < 2 ?
      "the function threw synchronously" : ".then threw synchronously");
    case "native": case "custom": return undefined;
    default: throw new Error("unknown throwsAsync observation");
  }
};

export function monitorHarnessThrow(ctx,path,{kind}) {
  const state = trace.runInContext(ctx,{timeout:1000});
  return (result,foreign) => {
    assert.equal(result,undefined,path);
    const n = ({shadow:3,invalid:16,sync:4,native:7})[kind] ?? 1;
    const rows = state.observations;
    assert.equal(rows.length,n,path);
    assert.deepEqual([...state.history],Array.from({length:n},(_,i)=>[i,~i]).flat(),path);
    assert.equal(new Set(rows.map(row=>row.promise)).size,n,path);
    for (let i=0;i<n;i++) {
      const row = rows[i], expected = failure(kind,i);
      const [ctor,func] = row.args;
      assert.ok(types.isPromise(row.promise),path);
      assert.ok(row.promise instanceof state.Promise,path);
      assert.equal(row.args.length,kind==="missing"?0:kind==="single"?1:kind==="shadow"&&i===0?3:2,path);
      assert.equal(row.calls,typeof func === "function" ? 1 : 0,path);
      assert.equal(row.out.length,2,path);
      if (expected === undefined) {
        assert.equal(row.out[0],true,path);
        assert.equal(row.out[1],undefined,path);
        assert.equal(row.inner[0],false,path);
        assert.equal(row.inner[1].constructor,ctor,path);
      } else {
        assert.equal(row.out[0],false,path);
        assert.equal(row.out[1].constructor,state.Test262Error,path);
        assert.equal(row.out[1].message,expected,path);
        if ("abrupt" in row) assert.notEqual(row.out[1],row.abrupt,path);
      }
      switch (kind) {
        case "native": assert.equal(ctor,state.native[i],path); break;
        case "custom": assert.equal(ctor,ctx.MyError,path); break;
        case "shadow": {
          const custom = rows[0].args[0];
          assert.notEqual(custom,state.TypeError,path);
          assert.equal(custom.name,"TypeError",path);
          assert.equal(ctor,i===1?state.TypeError:custom,path);
          assert.equal(row.inner[0],false,path);
          assert.equal(row.inner[1].constructor,i===2?state.TypeError:custom,path);
          break;
        }
        case "foreign":
          assert.equal(ctor,state.TypeError,path);
          assert.equal(row.inner[0],false,path);
          assert.equal(row.inner[1].constructor,foreign,path);
          assert.notEqual(ctor,foreign,path);
          break;
        case "wrong":
          assert.equal(ctor,state.Error,path);
          assert.equal(row.inner[0],false,path);
          assert.equal(row.inner[1].constructor,state.TypeError,path);
          break;
        case "sync":
          if (i < 2) assert.equal(row.abrupt.constructor,i?state.Test262Error:state.Error,path);
          else assert.equal(typeof row.value.then,"function",path);
          break;
        case "resolved":
          assert.ok(types.isPromise(func),path);
          assert.equal(row.input[0],true,path);
          assert.equal(row.input[1].constructor,state.Error,path);
          assert.equal(row.input[1].message,"it's-a-me, Chris Pratt",path);
          break;
        case "invalid":
          assert.equal(ctor,state.Test262Error,path);
          assert.equal(typeof func === "function",i>=6,path);
          if (i===5) assert.equal(typeof func.then,"function",path);
          if (i>=11) assert.notEqual(typeof row.value.then,"function",path);
          break;
        case "primitive": case "null": case "fulfilled":
          assert.equal(row.inner[0],kind==="fulfilled",path);
          assert.equal(row.inner[1],kind==="primitive"?3:kind==="null"?null:undefined,path);
          break;
      }
    }
  };
}
