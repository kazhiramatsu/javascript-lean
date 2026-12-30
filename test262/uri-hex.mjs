import { Script } from "node:vm";
import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/decodeURI/S15.1.3.1_A1.10_T1.js",{"sha256":"c2907f1491a4be1b7868f7d322bbae4b813f3e63ae52786ca04c17cfd2fbee96","kind":"continuation","probes":65514,"profile":"uriHex","name":"decodeURI","pre":"%C0%","after":""}],
  ["test/built-ins/decodeURI/S15.1.3.1_A1.11_T1.js",{"sha256":"de78bea284f8d8c02f0927b18e623cb194bf1074b5bbd4e91c6e7889511bb73e","kind":"continuation","probes":65514,"profile":"uriHex","name":"decodeURI","pre":"%E0%","after":"%A0"}],
  ["test/built-ins/decodeURI/S15.1.3.1_A1.11_T2.js",{"sha256":"93a0543f58cf1b36d5e90fe1089e432038605d35ffa5e0a6251ced5b445efb7c","kind":"continuation","probes":65514,"profile":"uriHex","name":"decodeURI","pre":"%E0%A0%","after":""}],
  ["test/built-ins/decodeURI/S15.1.3.1_A1.12_T1.js",{"sha256":"44c67b728cd6dc4ef96f694234a22242b923b0affaf7f79ec66907d20317d557","kind":"continuation","probes":65514,"profile":"uriHex","name":"decodeURI","pre":"%F0%","after":"%A0%A0"}],
  ["test/built-ins/decodeURI/S15.1.3.1_A1.12_T2.js",{"sha256":"700310ddd4bfa487e9a11ae160403f0510961564f59fb8abac1bc7e0ce294b17","kind":"continuation","probes":65514,"profile":"uriHex","name":"decodeURI","pre":"%F0%A0%","after":"%A0"}],
  ["test/built-ins/decodeURI/S15.1.3.1_A1.12_T3.js",{"sha256":"3e9a6309bad9d16611da84a2fda300bd9caaa07ee52ee1727336b8b3f986eb78","kind":"continuation","probes":65514,"profile":"uriHex","name":"decodeURI","pre":"%F0%A0%A0%","after":""}],
  ["test/built-ins/decodeURI/S15.1.3.1_A1.2_T1.js",{"sha256":"3df3875ad7f5886feb0f86e494221a45b9eebf0f6bc1791bbc7ba24e374156ed","kind":"first","probes":65514,"profile":"uriHex","name":"decodeURI","pre":"%","after":"1"}],
  ["test/built-ins/decodeURI/S15.1.3.1_A1.2_T2.js",{"sha256":"977308744f91c7afe4e93a6bb61694b93ed9af50a09d2d1d519d9324a2ab095a","kind":"second","probes":65514,"profile":"uriHex","name":"decodeURI","pre":"%1","after":""}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A1.10_T1.js",{"sha256":"acb714a6121726888d59222cfa7a56e4a61f2657c6d51d6d0db18df7fe564876","kind":"continuation","probes":65514,"profile":"uriHex","name":"decodeURIComponent","pre":"%C0%","after":""}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A1.11_T1.js",{"sha256":"7950a7f6df07eb7c92f0ca17328356d9b8ab6efaf7565987f5fa80c04a0dff83","kind":"continuation","probes":65514,"profile":"uriHex","name":"decodeURIComponent","pre":"%E0%","after":"%A0"}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A1.11_T2.js",{"sha256":"94fb758d9e8d8bb7d23b888442759e843c80d911a538f26a38d37d09d94b1542","kind":"continuation","probes":65514,"profile":"uriHex","name":"decodeURIComponent","pre":"%E0%A0%","after":""}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A1.12_T1.js",{"sha256":"374a363052e314a806e5dcdaff70f67d44d11a40a0a4376224babea09a11c9cf","kind":"continuation","probes":65514,"profile":"uriHex","name":"decodeURIComponent","pre":"%F0%","after":"%A0%A0"}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A1.12_T2.js",{"sha256":"c6739e651a16ad4f99bb64af24123acf2141a411f915e135262552470d2cc3dd","kind":"continuation","probes":65514,"profile":"uriHex","name":"decodeURIComponent","pre":"%F0%A0%","after":"%A0"}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A1.12_T3.js",{"sha256":"abd18e7c8ef2b6b4363a3419cdeb83017113f0dbe5af921dcd6c9ad11ca1da7b","kind":"continuation","probes":65514,"profile":"uriHex","name":"decodeURIComponent","pre":"%F0%A0%A0%","after":""}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A1.2_T1.js",{"sha256":"e99aaabbd291df900f11e31f5ed6063ec3de5c8e2768e599e8d7a9ab5c7c8d54","kind":"first","probes":65514,"profile":"uriHex","name":"decodeURIComponent","pre":"%","after":"1"}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A1.2_T2.js",{"sha256":"a788140a0897ff4a29565ae1eb608d1c911d50f5ac0c61aa3b602ba6edd1fa80","kind":"second","probes":65514,"profile":"uriHex","name":"decodeURIComponent","pre":"%1","after":""}],
]);

const profile = "uriHex";
const helpers = new Map(scripts);
const gate = pinned(cases,new Map([[profile,{scriptTimeoutMs:5000,includes:[],modes:["sloppy","strict"],flags:[]}]]),helpers);
export const { verifyEval, permitsEval } = gate;

// The decoder throws 65,514 times per mode. Keep checks, exception
// identity and rethrow in the disposable observer realm. Crossing into
// the host twice per code unit made this trace sensitive to runner load.
// Only this second execution omits V8 stack frames. None of the pinned
// bodies inspects a stack, and the original Script runs unchanged.
function traceInRealm(name,double,pre,after,intervals) {
  "use strict";
  const seen = new WeakSet(), decoder = globalThis[name], generate = String.fromCharCode;
  intervals=Array.from(intervals,range=>Array.from(range));
  const error = URIError, string = String;
  let generated = 0, checked = 0, i = 0, j = 0, pending, failure;
  function requireThat(good,message) {
    if (!good) {
      failure ??= message;
      throw new Error(message);
    }
  }
  Error.stackTraceLimit = 0;
  string.fromCharCode = new Proxy(generate,{
    apply(fn,self,args) {
      requireThat(self===string && generated===checked && i<intervals.length,"generation order");
      requireThat(globalThis.indexI===i && globalThis.indexJ===j && globalThis.result===true,"loop state");
      requireThat(args.length===(double?2:1) && args[0]===j && (!double || args[1]===j),"code units");
      const value=Reflect.apply(fn,self,args);
      requireThat(typeof value==="string" && value.length===args.length &&
        value.charCodeAt(0)===j && (!double || value.charCodeAt(1)===j),"generated string");
      pending=pre+value+after;
      generated++;
      return value;
    }
  });
  globalThis[name] = new Proxy(decoder,{
    apply(fn,self,args) {
      requireThat(generated===checked+1 && args.length===1 && args[0]===pending,"decoder input");
      try {
        Reflect.apply(fn,self,args);
      } catch(e) {
        requireThat(e instanceof error && Object.getPrototypeOf(e)===error.prototype,"URIError brand");
        requireThat(!seen.has(e),"reused URIError");
        seen.add(e);
        checked++;
        if (j===intervals[i][1]) {
          i++;
          j=i<intervals.length?intervals[i][0]:65536;
        } else j++;
        throw e;
      }
      requireThat(false,"missing URIError");
    }
  });
  return () => ({generated,checked,i,j,failure});
}

const install = new Script("("+traceInRealm.toString()+")",{filename:"uri-hex-observer.js"});
const intervals=[[0,47],[58,64],[71,96],[103,65535]];

export function installHexTrace(ctx,path,{name,kind,pre,after,probes}) {
  assert.ok(name==="decodeURI" || name==="decodeURIComponent",path);
  assert.equal(probes,65514,path);
  assert.notEqual(ctx.Error,Error,path);
  const observe=install.runInContext(ctx,{timeout:1000});
  const read=observe(name,kind==="continuation",pre,after,intervals);
  return ()=>{
    const {generated,checked,i,j,failure}=read();
    assert.equal(failure,undefined,path);
    assert.deepEqual([generated,checked,i,j],[probes,probes,4,65536],path);
  };
}

function capture(ctx,path,spec,instrument) {
  const verify=instrument ? installHexTrace(ctx,path,spec) : undefined;
  return result=>{
    assert.equal(result,undefined,path);
    verify?.();
    assert.equal(ctx.result,true,path);
    assert.equal(ctx.indexI,4,path);
    assert.equal(ctx.indexJ,65536,path);
    assert.deepEqual(Array.from(ctx.interval,x=>[...x]),intervals,path);
  };
}

function monitor(ctx,row,mode,spec,source) {
  const guard = gate;
  guard.requireSource(row,spec,source);
  const finish = capture(ctx,row.path,spec,false);
  return result => {
    finish(result);
    guard.trace(row,mode,spec,source,other => capture(other,row.path,spec,true));
  };
}

export const uriHex = makeObserver(cases,monitor);
