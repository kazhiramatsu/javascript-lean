import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { isAbsolute } from "node:path";
import { fileURLToPath } from "node:url";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { sha256 } from "./inventory.mjs";
import { scripts } from "./function-checked.mjs";
import { immutableNode, immutableFlag } from "./typed-immutable.mjs";

const cases = new Map([
  ["test/built-ins/Uint8Array/prototype/setFromBase64/throws-when-target-is-backed-by-immutable-arraybuffer.js",{"sha256":"fee923a3c18559334074de13d909df5121a3231fbc5590a73295679a21924b4c","kind":"setFromBase64","profile":"typedImmutableUint8","features":["TypedArray","uint8array-base64","immutable-arraybuffer"],"includes":["testTypedArray.js","compareArray.js"]}],
  ["test/built-ins/Uint8Array/prototype/setFromHex/throws-when-target-is-backed-by-immutable-arraybuffer.js",{"sha256":"073d49425690beff81d18ed6e2048453fe5242bd0eed3f76d8672a9fbec9d756","kind":"setFromHex","profile":"typedImmutableUint8","features":["TypedArray","uint8array-base64","immutable-arraybuffer"],"includes":["testTypedArray.js","compareArray.js"]}],
]);


const entry=fileURLToPath(import.meta.url);
const helpers=new Map([...scripts,
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
]);

export const typedImmutableUint8Profile=path=>cases.get(path)?.profile;

export function typedImmutableUint8Metadata(row,profile) {
  const spec=cases.get(row.path);
  assert.ok(spec,row.path);
  assert.equal(spec.profile,profile,row.path);
  assert.equal(spec.sha256,row.sha256,row.path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],spec.features,spec.includes,[...helpers.keys()]],row.path);
}

function validate({row,source,profile,loaded}) {
  typedImmutableUint8Metadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  assert.deepEqual(Object.keys(loaded),[...helpers.keys()],row.path);
  for (const [name,digest] of helpers) {
    assert.equal(typeof loaded[name],"string",name);
    assert.equal(sha256(loaded[name]),digest,name);
  }
  return cases.get(row.path);
}

const before=[1,2,3,4], after=[102,111,111,4];
const slots=["alphabet","lastChunkHandling"];
const input=spec=>spec.kind==="setFromBase64" ? "Zm9v" : "666f6f";
const label=spec=>spec.kind==="setFromBase64" ? "non-empty base64" : "non-empty hex";
const message=spec=>label(spec)+" Expected a TypeError to be thrown but no exception was thrown at all";
const suffix=" (Testing with Uint8Array and makeImmutableArrayBuffer.)";
const proto=Object.getPrototypeOf;
const own=Object.getOwnPropertyDescriptor;

function storage(ctx,ab,locked,bytes) {
  assert.equal(proto(ab),ctx.ArrayBuffer.prototype);
  assert.equal(ab.immutable,locked);
  assert.equal(ab.detached,false);
  assert.equal(ab.resizable,false);
  assert.equal(ab.byteLength,4);
  assert.equal(ab.maxByteLength,4);
  const view=new ctx.DataView(ab);
  assert.deepEqual([0,1,2,3].map(i=>view.getUint8(i)),bytes);
  assert.deepEqual([...new ctx.Uint8Array(ab)],bytes);
}

function report(ctx,result,s) {
  assert.equal(proto(result),ctx.Object.prototype);
  assert.deepEqual(Reflect.ownKeys(result),["read","written"]);
  for(const [key,value] of [["read",s.length],["written",s.length ? 3 : 0]])
    assert.deepEqual(own(result,key),{value,writable:true,enumerable:true,configurable:true});
}

function failure(ctx,e,expected) {
  assert.ok(e instanceof ctx.Test262Error,"Review changed immutable Uint8Array behavior");
  assert.equal(proto(e),ctx.Test262Error.prototype);
  assert.equal(e.constructor,ctx.Test262Error);
  assert.equal(e.message,expected);
}

function original(script,ctx,spec) {
  let caught;
  try { script.runInContext(ctx,{timeout:1000}); }
  catch(error) { caught=error; }
  failure(ctx,caught,message(spec)+suffix);
  return caught;
}

// Only the auxiliary replay installs traps. The original fails inside its
// first assertion. No later source assertion is counted as executed.
function monitor(ctx,spec) {
  const TA=ctx.Uint8Array, base=spec.kind==="setFromBase64";
  assert.equal(ctx.typedArrayCtorArgFactories.at(-1),ctx.makeImmutableArrayBuffer);
  assert.equal(typeof ctx.makeImmutableArrayBuffer,"function");
  let phase="helper", old, transferred, callbackError, view, actual;
  const getters=[];
  function expect(step) { assert.equal(phase,step); }
  function watch(holder,key,apply) {
    const d=own(holder,key);
    Object.defineProperty(holder,key,{...d,value:new Proxy(d.value,{apply})});
  }

  watch(ctx,"testWithAllTypedArrayConstructors",(fn,self,args)=>{
    expect("helper");
    assert.equal(args.length,3);
    assert.deepEqual([...args[1]],[TA]);
    assert.deepEqual([...args[2]],["immutable"]);
    phase="callback";
    args[0]=new Proxy(args[0],{apply(f,that,args) {
      expect("callback");
      assert.equal(args.length,2);
      assert.equal(args[0],TA);
      assert.equal(args[1].name,"bound makeImmutableArrayBuffer");
      phase="factory";
      args[1]=new Proxy(args[1],{apply(make,receiver,pair) {
        expect("factory");
        assert.equal(pair.length,1);
        assert.deepEqual([...pair[0]],["1","2","3","4"]);
        phase="transfer";
        const value=Reflect.apply(make,receiver,pair);
        expect("returned");
        assert.equal(value,transferred);
        phase="throws";
        return value;
      }});
      let caught;
      try { Reflect.apply(f,that,args); }
      catch(e) { caught=e; }
      expect("failed");
      failure(ctx,caught,message(spec));
      assert.equal(caught,callbackError);
      phase="annotate";
      throw caught;
    }});
    return Reflect.apply(fn,self,args);
  });
  watch(ctx.ArrayBuffer.prototype,"transferToImmutable",(f,self,args)=>{
    expect("transfer");
    assert.equal(args.length,0);
    old=self;
    storage(ctx,old,false,before);
    transferred=Reflect.apply(f,self,args);
    assert.notEqual(transferred,old);
    assert.ok(old.detached);
    assert.equal(old.byteLength,0);
    storage(ctx,transferred,true,before);
    phase="returned";
    return transferred;
  });
  watch(ctx.assert,"compareArray",()=>assert.fail("unreachable after first assert.throws"));
  watch(ctx.assert,"throws",(f,self,args)=>{
    expect("throws");
    assert.equal(args.length,3);
    assert.equal(args[0],ctx.TypeError);
    assert.equal(typeof args[1],"function");
    assert.equal(args[2],label(spec));
    phase="invoke";
    try { Reflect.apply(f,self,args); }
    catch(error) { callbackError=error; }
    expect("normal");
    failure(ctx,callbackError,message(spec));
    phase="failed";
    throw callbackError;
  });
  watch(TA.prototype,spec.kind,(f,self,args)=>{
    expect("invoke");
    view=self;
    assert.equal(proto(view),TA.prototype);
    assert.equal(view.byteOffset,0);
    assert.equal(view.byteLength,4);
    assert.equal(view.buffer,transferred);
    storage(ctx,transferred,true,before);
    assert.deepEqual([...view],before);
    assert.equal(args.length,base ? 2 : 1);
    assert.equal(args[0],input(spec));
    if(base) {
      const options=args[1];
      assert.equal(proto(options),ctx.Object.prototype);
      assert.deepEqual(Reflect.ownKeys(options),slots);
      for (const key of slots) {
        const d=own(options,key);
        assert.equal(typeof d.get,"function");
        assert.equal(d.set,undefined);
        Object.defineProperty(options,key,{...d,get:new Proxy(d.get,{apply(g,receiver,argv){
          assert.equal(receiver,options);
          assert.equal(argv.length,0);
          storage(ctx,transferred,true,before);
          getters.push(key);
          const x=Reflect.apply(g,receiver,argv);
          assert.equal(x,undefined);
          return x;
        }})});
      }
    }
    actual=Reflect.apply(f,self,args);
    report(ctx,actual,input(spec));
    assert.deepEqual(getters,base ? slots : []);
    storage(ctx,transferred,true,after);
    assert.deepEqual([...view],after);
    phase="normal";
    return actual;
  });
  return final=>{
    expect("annotate");
    assert.equal(final,callbackError);
    assert.equal(old.detached,true);
    assert.equal(view.buffer,transferred);
    assert.deepEqual([...view],after);
    storage(ctx,transferred,true,after);
    report(ctx,actual,input(spec));
  };
}

// Independent controls. Neither the empty call nor the mutable view is
// reached by the failing original. They do not count as source observations.
function controls(ctx,spec,mode,locked) {
  const decl=mode==="strict" ? '"use strict";\n' : "";
  const script=new Script(decl+`
    (() => {
      const name=${JSON.stringify(spec.kind)};
      const base=name==="setFromBase64";
      const original=new Uint8Array([1,2,3,4]).buffer;
      const buffer=${locked} ? original.transferToImmutable() : original;
      const ta=new Uint8Array(buffer);
      const log=[];
      const opts={
        get alphabet() {
          log.push(["alphabet",this===opts,arguments.length,...ta]);
          return undefined;
        },
        get lastChunkHandling() {
          log.push(["lastChunkHandling",this===opts,arguments.length,...ta]);
          return undefined;
        }
      };
      const calls=[];
      function attempt(s) {
        log.length=0;
        const prior=[...ta], before=buffer.immutable;
        const result=base ? ta[name](s,opts) : ta[name](s);
        calls.push({s,prior,before,result,log:log.slice(),after:[...ta],locked:buffer.immutable});
      }
      attempt(base ? "Zm9v" : "666f6f");
      attempt("");
      let fillResult,fillError;
      try { fillResult=ta.fill(0); }
      catch(e) { fillError=e; }
      return {original,buffer,ta,calls,fillResult,fillError};
    })()
  `,{filename:"immutable-Uint8Array-controls"});
  const {original,buffer,ta,calls,fillResult,fillError}=script.runInContext(ctx,{timeout:1000});
  assert.equal(calls.length,2);
  assert.equal(original.detached,locked);
  assert.equal(buffer===original,!locked);
  assert.equal(ta.buffer,buffer);
  assert.equal(proto(ta),ctx.Uint8Array.prototype);
  assert.equal(ta.byteOffset,0);
  assert.equal(ta.length,4);
  assert.notEqual(calls[0].result,calls[1].result);
  for(const [i,c] of calls.entries()) {
    const source=i===0 ? input(spec) : "";
    const prior=i===0 ? before : after;
    assert.equal(c.s,source);
    assert.equal(c.before,locked);
    assert.equal(c.locked,locked);
    assert.deepEqual([...c.prior],prior);
    assert.deepEqual([...c.after],after);
    report(ctx,c.result,source);
    const expected=spec.kind==="setFromBase64" ? slots.map(k=>[k,true,0,...prior]) : [];
    assert.deepEqual(Array.from(c.log,a=>[...a]),expected);
  }
  if(locked) {
    assert.equal(fillResult,undefined);
    assert.ok(fillError instanceof ctx.TypeError);
    assert.equal(proto(fillError),ctx.TypeError.prototype);
    storage(ctx,buffer,true,after);
  } else {
    assert.equal(fillError,undefined);
    assert.equal(fillResult,ta);
    storage(ctx,buffer,false,[0,0,0,0]);
  }
}

function isolated(payload) {
  const {row,source,loaded}=payload;
  const spec=validate(payload);
  assert.equal(process.version,immutableNode);
  assert.ok(process.execArgv.includes(immutableFlag));
  const constructors=new Set();
  function realm(includeHarness) {
    const ctx=scriptContext({codeGeneration:{strings:false,wasm:false}});
    assert.ok(!constructors.has(ctx.Uint8Array));
    constructors.add(ctx.Uint8Array);
    if(includeHarness) for(const [name,digest] of helpers) {
      const code=loaded[name];
      assert.equal(sha256(code),digest,name);
      new Script(code,{filename:"harness/"+name}).runInContext(ctx,{timeout:1000});
    }
    return ctx;
  }
  const complete=[];
  for (const mode of row.modes) {
    const code=(mode==="strict" ? '"use strict";\n' : "")+source;
    const script=new Script(code,{filename:row.path});
    const first=original(script,realm(true),spec);
    const trace=realm(true);
    const finish=monitor(trace,spec);
    const second=original(script,trace,spec);
    assert.equal(second.message,first.message);
    finish(second);
    for(const locked of [false,true]) controls(realm(false),spec,mode,locked);
    complete.push(mode);
  }
  assert.equal(constructors.size,8);
  return {hash:row.sha256,modes:complete,observed:"Test262Error",profile:spec.profile};
}

export function observeTypedImmutableUint8({row,source,profile},harness) {
  const loaded=Object.fromEntries(row.harness.map(key=>[key,harness.get(key)]));
  const payload={row,source,profile,loaded};
  validate(payload);
  const exe=process.env.TEST262_TEMPORAL_NODE;
  assert.ok(exe && isAbsolute(exe),"expected pinned Node "+immutableNode);
  const result=JSON.parse(execFileSync(exe,[immutableFlag,"--unhandled-rejections=strict",entry],{
    input:JSON.stringify(payload),stdio:"pipe",encoding:"utf8",timeout:15000,
    env:{...process.env,NODE_OPTIONS:""},
  }));
  assert.deepEqual(result,{hash:row.sha256,modes:row.modes,observed:"Test262Error",profile},row.path);
  return row.modes.length;
}

if(process.argv[1]===entry) {
  console.log(JSON.stringify(isolated(JSON.parse(readFileSync(0,"utf8")))));
}
