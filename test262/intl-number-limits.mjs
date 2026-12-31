import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";

const pins=new Map([
  ["test/intl402/NumberFormat/prototype/format/intl-mathematical-bounds.js","82298ac6aceb5d07c9f286d3ae292fafc7e320f96ef6acc1f8326873f58dd9e0"]
]);
export const intlNumberLimitsSite=path=>pins.has(path);
export const intlNumberLimitsProfile=path=>pins.has(path)?"intlNumberLimits":undefined;
export function intlNumberLimitsMetadata(row,profile) {
  const {path}=row;
  assert.ok(pins.has(path),path);
  assert.equal(profile,intlNumberLimitsProfile(path),path);
  assert.equal(row.sha256,pins.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

const M=(1n<<1024n)-(1n<<970n);
const probes=[
  ["positive decimal",10,""],["negative decimal",10,"-"],
  ["hexadecimal",16,"0x"],["binary",2,"0b"],["octal",8,"0o"]
];

function inputs() {
  return probes.flatMap(([key,radix,tag])=>[M,M-1n].map((n,i)=>({
    label:key+(i?" below":" boundary"), value:tag+n.toString(radix), sign:tag==="-",
    equal:i===0, exact:tag==="-"?-n:n,
  })));
}

export function preflightIntlNumberLimits(ctx,path) {
  assert.ok(pins.has(path),path);
  assert.equal(typeof ctx.BigInt,"function",path);
  const nf=new ctx.Intl.NumberFormat(), out=nf.format;
  assert.equal(nf.format,out,path);
  for(const sign of [false,true]) for(const n of [M,M-1n])
    assert.notEqual(out(sign?-n:n),out(sign?-Infinity:Infinity),path);
}

// Capture effective overflow choices for diagnostics without inferring
// which internal conversion or instruction any particular engine used.
export function sampleIntlNumberLimits(ctx) {
  const out=new ctx.Intl.NumberFormat().format;
  return inputs().map(({label,value,sign,exact})=>{
    const got=out(value),inf=out(sign?-Infinity:Infinity),finite=out(exact);
    return {label,equalsInfinity:got===inf,equalsExact:got===finite,finiteDistinct:finite!==inf};
  });
}

export function traceIntlNumberLimits(ctx,script,path) {
  preflightIntlNumberLimits(ctx,path);
  const undo=[], events=[{what:"new"},{what:"infinity",value:Infinity,sign:false},
    {what:"infinity",value:-Infinity,sign:true}];
  const big=sign=>({label:sign?"negative BigInt":"positive BigInt",sign,
    value:sign?-M:M,equal:false,exact:sign?-M:M});
  for(const line of [big(false),big(true),...inputs()]) {
    if(typeof line.value==="bigint") events.push({what:"BigInt"});
    events.push({what:"format",...line},{what:line.equal?"sameValue":"notSameValue",...line});
  }
  let cursor=0,count=0,receiver,bound,output;
  const inf=[];
  const hook=(o,k,h)=>hookNumberUnit(undo,o,k,h,path);
  const proto=ctx.Intl.NumberFormat.prototype;
  const getter=Object.getOwnPropertyDescriptor(proto,"format");
  function pop(want) {
    const step=events[cursor++];
    assert.equal(step?.what,want,`${path} event ${cursor}`);
    return step;
  }
  try {
    hook(ctx.Intl,"NumberFormat",{construct(fn,args,target) {
      pop("new");
      assert.equal(target,ctx.Intl.NumberFormat,path);
      assert.equal(args.length,0,path);
      receiver=Reflect.construct(fn,args,fn);
      return receiver;
    }});
    hook(ctx,"BigInt",{apply(fn,t,args) {
      pop("BigInt");
      assert.deepEqual(Array.from(args),[M.toString()],path);
      const n=Reflect.apply(fn,t,args);
      assert.equal(n,M,path);
      return n;
    }});
    // nf.format retrieves the bound function before argument evaluation.
    let wrapper;
    let gets=0;
    Object.defineProperty(proto,"format",{...getter,get:new Proxy(getter.get,{apply(fn,t,args) {
      assert.equal(t,receiver,path);
      assert.equal(args.length,0,path);
      const original=Reflect.apply(fn,t,args);
      if(bound===undefined) bound=original;
      assert.equal(original,bound,path);
      gets++;
      if(wrapper===undefined) wrapper=new Proxy(original,{apply(format,self,x) {
        assert.equal(self,receiver,path);
        const isRef=cursor<3;
        const row=pop(isRef?"infinity":"format");
        assert.deepEqual(Array.from(x),[row.value],path);
        const got=Reflect.apply(format,self,x);
        assert.equal(typeof got,"string",path);
        if(isRef) inf[+row.sign]=got;
        else {
          const tag=`${path} ${row.label}`;
          const finite=Reflect.apply(format,self,[row.exact]);
          assert.notEqual(finite,inf[+row.sign],tag);
          assert.equal(got,row.equal?inf[+row.sign]:finite,tag);
          output=got;
        }
        return got;
      }});
      return wrapper;
    }})});
    undo.unshift(()=>Object.defineProperty(proto,"format",getter));
    for(const method of ["sameValue","notSameValue"]) hook(ctx.assert,method,{apply(fn,t,args) {
      const row=pop(method);
      assert.equal(args.length,3,path);
      assert.equal(args[0],output,path);
      assert.equal(args[1],inf[+row.sign],path);
      assert.equal(typeof args[2],"string",path);
      assert.equal(args[0]===args[1],row.equal,`${path} ${row.label}`);
      const result=Reflect.apply(fn,t,args);
      count++;
      return result;
    }});
    assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
    assert.equal(cursor,events.length,path);
    assert.equal(gets,14,path);
    assert.equal(count,12,path);
    return count;
  } finally {
    for(const restore of undo) restore();
  }
}
