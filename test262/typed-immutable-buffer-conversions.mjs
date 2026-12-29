import assert from "node:assert/strict";
import { immutableBufferVM } from "./immutable-buffer-vm.mjs";

const cases = new Map([
  ["test/built-ins/ArrayBuffer/prototype/sliceToImmutable/argument-coercion.js",{"sha256":"31bc9875da5a2cfad2ed2e97edce51557899f74545d608d832ade4657402b811","kind":"argument-coercion","profile":"typedImmutableBufferConversions","shared":false,"probes":38893,"slice":true,"features":["immutable-arraybuffer"],"includes":["compareArray.js"]}],
  ["test/built-ins/ArrayBuffer/prototype/transferToImmutable/new-length-coercion.js",{"sha256":"ee209818e3401927f0daa1703808ab4184d6004bc3b1bcc2a40e86b7ba21a5ae","kind":"new-length-coercion","profile":"typedImmutableBufferConversions","shared":false,"probes":256,"slice":false,"features":["immutable-arraybuffer"],"includes":["compareArray.js"]}],
]);

// The auxiliary realm observes the same unedited source as the primary run.
// Use an independent compact table. Do not derive expected results from a
// native copy or by coercing the arguments a second time.
function inputs(slice) {
  return [
    [0,0],[1,1],[10,10],[0.9,0],[1.9,1],[-0.9,0],
    ...(slice ? [[-1,-1],[-1.9,-1],[-2.9,-2]] : []),
    [-0,0],[null,0],[false,0],[true,1],["",0],["8",8],["+9",9],
    ...(slice ? [["-9",-9]] : []),
    ["10e0",10],["+1.1E+1",11],["+.12e2",12],["130e-1",13],
    ["0b1110",14],["0XF",15],["0xf",15],["0o20",16],
    [NaN,0],["7up",0],["1_0",0],["0x00_ff",0],
    ...(slice ? [[-32,0],["-32",0],[-Infinity,0],["-Infinity",0],
      [33,32],["33",32],[2**53,32],["9007199254740992",32],[Infinity,32],["Infinity",32]] : []),
  ];
}

const pad = "\t\v\f\uFEFF\u3000\n\r\u2028\u2029";
const padded = v => pad + (Object.is(v,-0) ? "-0" : String(v)) + pad;
const inText = v => ["number","string"].includes(typeof v);
const pos = x => x < 0 ? 32+x : x;
const byte = i => i<8 ? i+1 : 0;
const newObject = Symbol(), raised = Symbol();
const raw = value => ({value,events:[],logs:[]});

function boxed(name,value,form,prefix = "") {
  const build = (key,out) => ({key,out});
  if (form===3) return {name,events:[build(Symbol.toPrimitive,value)],
    logs:[prefix ? prefix+"[Symbol.toPrimitive](number)" : "Symbol.toPrimitive(number)"]};
  const label = prefix ? prefix+"." : "";
  if (form===2) return {name,events:[build("valueOf",newObject),build("toString",value)],
    logs:[label+"valueOf",label+"toString"]};
  return {name,events:[build("valueOf",value)],logs:[label+"valueOf"]};
}

function invalid(ctx,bad) {
  const fresh = bad[0][0];
  assert.equal(typeof fresh,"symbol");
  assert.equal(Symbol.keyFor(fresh),undefined);
  assert.equal(fresh.description,"1");
  return [fresh,ctx.Symbol.for("1"),1n];
}

function* schedule(ctx,slice) {
  yield {args:[],size:8,init:true};
  yield {args:slice ? [raw(undefined),raw(undefined)] : [raw(undefined)],size:8,init:true};
  const rows = inputs(slice);
  if (slice) {
    for (const phase of ["direct","padded","hooks"]) {
      for (const [i,[start,left]] of rows.entries()) {
        for (const [j,[end,right]] of rows.entries()) {
          const offset = pos(left), size = Math.max(0,pos(right)-offset);
          if (phase==="direct") yield {args:[raw(start),raw(end)],offset,size,i,j};
          if (phase==="padded" && inText(start) && inText(end))
            yield {args:[raw(padded(start)),raw(padded(end))],offset,size,i,j};
          if (phase==="hooks") for (const [lo,hi] of [[1,1],[2,1],[2,2],[2,3],[3,3]])
            yield {args:[boxed("objStart",start,lo,"start"),boxed("objEnd",end,hi,"end")],
              offset,size,i,j,trace:true};
        }
      }
    }
    const bad = [...invalid(ctx,ctx.badInputs),ctx.badInputs[3][0]];
    for (const [i,v] of bad.entries()) {
      const err = i===3 ? ctx.CustomError : ctx.TypeError;
      const fail = i===3 ? {value:v,events:[{key:"valueOf",out:raised}],logs:[]} : raw(v);
      const good = boxed("objGood",rows[i][0],1,"good");
      yield {args:[fail,{...good,events:[],logs:[]}],err,i,trace:true};
      yield {args:[good,fail],err,i,trace:true,reuse:true};
    }
  } else {
    for (const rejecting of [false,true]) {
      const data = !rejecting ? rows.map(([v,size])=>[v,{size}]) :
        [...[-1,2**53,Infinity,-Infinity].map(v=>[v,{err:ctx.RangeError}]),
          ...invalid(ctx,ctx.badLengths.slice(4)).map(v=>[v,{err:ctx.TypeError}])];
      for (const phase of ["direct","padded","hooks"]) for (const [i,[v,answer]] of data.entries()) {
        if (phase==="direct") yield {args:[raw(v)],...answer,i};
        if (phase==="padded" && inText(v)) yield {args:[raw(padded(v))],...answer,i};
        if (phase==="hooks") for (const form of [1,2,3])
          yield {args:[boxed("objLength",v,form)],...answer,i,trace:true};
      }
    }
  }
  for (const form of [2,3])
    yield {args:[boxed(slice?"objBad":"objLength",newObject,form)],err:ctx.TypeError,trace:true};
}

function monitor(obj,key,apply) {
  const desc = Object.getOwnPropertyDescriptor(obj,key);
  Object.defineProperty(obj,key,{...desc,value:new Proxy(desc.value,{apply})});
  return () => Object.defineProperty(obj,key,desc);
}

// Install observers only for the duration of the built-in call. In particular
// the message formatter also reads the throwing object's toString method.
function call(ctx,path,step,fn,buffer,args) {
  const remove = [], events = [];
  let output, error;
  try {
    assert.equal(args.length,step.args.length,path);
    for (const [i,slot] of step.args.entries()) {
      const obj = args[i];
      assert.equal(obj,slot.name ? ctx[slot.name] : slot.value,path);
      if (!obj || typeof obj !== "object") continue;
      for (const key of ["valueOf","toString",Symbol.toPrimitive]) {
        if (!Object.hasOwn(obj,key)) continue;
        remove.push(monitor(obj,key,(method,self,actual) => {
          const e = {i,key,self,actual};
          events.push(e);
          try { return (e.result = Reflect.apply(method,self,actual)); }
          catch (err) { e.error = err; throw err; }
        }));
      }
    }
    try { output = Reflect.apply(fn,buffer,args); }
    catch (err) { error = err; }
  } finally {
    for (const restore of remove.reverse()) restore();
  }
  let at = 0;
  for (const [i,slot] of step.args.entries()) for (const expected of slot.events) {
    const e = events[at++];
    assert.ok(e,path);
    assert.equal(e.i,i,path);
    assert.equal(e.self,args[i],path);
    assert.equal(e.key,expected.key,path);
    if (expected.key === Symbol.toPrimitive) {
      assert.equal(e.actual.length,1,path);
      assert.equal(e.actual[0],"number",path);
    } else assert.equal(e.actual.length,0,path);
    if (expected.out===raised) {
      assert.equal(e.error,error,path);
      assert.equal(e.error.constructor,ctx.CustomError,path);
    } else {
      assert.equal(e.error,undefined,path);
      if (expected.out===newObject) {
        assert.equal(Object.getPrototypeOf(e.result),ctx.Object.prototype,path);
        assert.equal(Reflect.ownKeys(e.result).length,0,path);
      } else assert.equal(e.result,expected.out,path);
    }
  }
  assert.equal(at,events.length,path);
  return {output,error};
}

function sequence(actual,expected,path) {
  assert.equal(actual.length,expected.length,path);
  for (let i=0;i<expected.length;i++) assert.equal(actual[i],expected[i],path);
}

function instrument(ctx,spec,path) {
  const {slice} = spec, plan = schedule(ctx,slice);
  const pending = [], fresh = new WeakSet();
  let previous, assertion, probes = 0;
  const source = (value,n) => {
    assert.equal(Object.getPrototypeOf(value),ctx.ArrayBuffer.prototype,path);
    assert.equal(value.immutable,false,path);
    assert.equal(value.detached,false,path);
    assert.equal(value.resizable,false,path);
    assert.equal(value.byteLength,n,path);
    const view = new ctx.Uint8Array(value);
    for (let j=0;j<n;j++) assert.equal(view[j],n===32?byte(j):0,path);
  };
  const record = value => {
    assert.ok(!fresh.has(value),path);
    fresh.add(value);
  };
  monitor(ctx.ArrayBuffer.prototype,slice?"sliceToImmutable":"transferToImmutable",(fn,b,args)=>{
    assert.equal(pending.length,0,path);
    const step = plan.next().value;
    assert.ok(step,path);
    const n = slice&&!step.init ? 32 : 8;
    if (step.reuse) assert.equal(b,previous,path);
    else record(b);
    previous = b;
    source(b,n);
    if (step.i!==undefined) assert.equal(ctx.i,step.i,path);
    if (step.j!==undefined) assert.equal(ctx.j,step.j,path);
    assert.equal(assertion?.error,step.err,path);
    if (step.trace) assert.equal(ctx.calls.length,0,path);
    const {output,error} = call(ctx,path,step,fn,b,args);
    if (slice || step.err) source(b,n);
    else {
      assert.equal(b.detached,true,path);
      assert.equal(b.byteLength,0,path);
    }
    if (step.err) {
      assert.equal(error?.constructor,step.err,path);
      assert.equal(Object.getPrototypeOf(error),step.err.prototype,path);
      assert.equal(assertion.caught,false,path);
      assertion.caught = true;
    } else {
      assert.equal(error,undefined,path);
      record(output);
      assert.equal(Object.getPrototypeOf(output),ctx.ArrayBuffer.prototype,path);
      assert.equal(output.immutable,true,path);
      assert.equal(output.resizable,false,path);
      assert.equal(output.detached,false,path);
      assert.equal(output.byteLength,step.size,path);
      assert.equal(output.maxByteLength,step.size,path);
      const bytes = Array.from({length:step.size},(_,k)=>step.offset===undefined?0:byte(step.offset+k));
      sequence(new ctx.Uint8Array(output),bytes,path);
      pending.push({key:"sameValue",expected:step.size});
      if (slice&&!step.init) pending.push({key:"compareArray",expected:bytes,output},
        {key:"sameValue",expected:true});
    }
    if (step.trace) {
      const logs = step.args.flatMap(a=>a.logs);
      sequence(ctx.calls,logs,path);
      pending.push({key:"compareArray",expected:logs,calls:ctx.calls});
    }
    if (step.err) throw error;
    return output;
  });

  for (const key of ["sameValue","compareArray","throws"]) {
    monitor(ctx.assert,key,(fn,self,a) => {
      probes++;
      assert.equal(a.length,3,path);
      assert.equal(typeof a[2],"string",path);
      if (key==="throws") {
        assert.equal(assertion,undefined,path);
        assert.equal(pending.length,0,path);
        assertion = {error:a[0],caught:false};
        const result = Reflect.apply(fn,self,a);
        assert.ok(assertion.caught,path);
        assertion = undefined;
        return result;
      }
      const check = pending.shift();
      assert.equal(check?.key,key,path);
      if (key==="sameValue") {
        assert.equal(a[0],check.expected,path);
        assert.equal(a[1],check.expected,path);
      } else {
        if (check.output) {
          assert.equal(Object.getPrototypeOf(a[0]),ctx.Uint8Array.prototype,path);
          assert.equal(a[0].buffer,check.output,path);
        } else assert.equal(a[0],check.calls,path);
        sequence(a[0],check.expected,path);
        sequence(a[1],check.expected,path);
      }
      return Reflect.apply(fn,self,a);
    });
  }
  return () => {
    assert.equal(plan.next().done,true,path);
    assert.equal(pending.length,0,path);
    assert.equal(assertion,undefined,path);
    assert.equal(ctx.whitespace,pad,path);
    const data = inputs(slice), observed = slice ? ctx.goodInputs : ctx.goodLengths;
    assert.equal(observed.length,data.length,path);
    for (const [i,pair] of data.entries()) sequence(observed[i],pair,path);
    return probes;
  };
}

export const { identify:typedImmutableBufferConversionsProfile, metadata:typedImmutableBufferConversionsMetadata,
  observe:observeTypedImmutableBufferConversions } = immutableBufferVM(import.meta.url,cases,instrument);
