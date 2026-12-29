import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/Number/S9.3.1_A2_U180E.js",{"sha256":"532af221b0dce9f17df064de9e67a89e3eacfae50acfa8928737d72608654dca","kind":"singleMVS","probes":1,"profile":"numberSpelling"}],
  ["test/built-ins/Number/S9.3.1_A3_T2.js",{"sha256":"5a36aad60d3cb75cc27f4b1449166f12a3e54f9cc27923502e21705abe91f3e3","kind":"spaces","probes":4,"profile":"numberSpelling"}],
  ["test/built-ins/Number/S9.3.1_A3_T2_U180E.js",{"sha256":"df8f76eb9d52726f76b404f60ba8086f312c605cb962a1d6c66f22f89dfdb9b6","kind":"endingMVS","probes":4,"profile":"numberSpelling"}],
  ["test/built-ins/Number/S9.3.1_A4_T2.js",{"sha256":"6d5ab8b433190959b91ae30c9df35ece3ff424d06d6a9f40b9618b4cdbd4a2ca","kind":"positive","probes":7,"profile":"numberSpelling"}],
  ["test/built-ins/Number/S9.3.1_A5_T3.js",{"sha256":"88a9e43319eecadb65ad99515f6e94de4ddc48c1353e1d7a31eb1138d717be10","kind":"negative","probes":9,"profile":"numberSpelling"}],
  ["test/built-ins/Number/S9.3.1_A6_T1.js",{"sha256":"1ae9df8e54f2550b853383b5a1afbc0279c0cd984468fd0c0db5c30db8b9b427","kind":"unbounded","probes":4,"profile":"numberSpelling"}],
  ["test/built-ins/Number/S9.3.1_A6_T2.js",{"sha256":"a3d20efefb1926b4781279ba9da8b5740dcc18ed870d8858fa94245c97c7bf64","kind":"split","probes":4,"profile":"numberSpelling"}],
]);

const profile = "numberSpelling";
const helpers = new Map(scripts);
const gate = pinned(cases,new Map([[profile,{includes:[],modes:["sloppy","strict"],flags:[]}]]),helpers);
export const { verifyEval, permitsEval } = gate;
function track(holder,key,apply) {
  const d=Object.getOwnPropertyDescriptor(holder,key);
  assert.equal(typeof d?.value,"function");
  Object.defineProperty(holder,key,{...d,value:new Proxy(d.value,{apply})});
}


// Exact nearest binary64 encodings for 12345678 times 10 to powers -4,
// 86 and -94. Do not parse the decimal spellings to obtain an oracle.
function encoded(bits) {
  const view = new DataView(new ArrayBuffer(8));
  view.setBigUint64(0,bits);
  return view.getFloat64(0);
}
const mantissa = encoded(0x40934a456d5cfaadn);
const huge = encoded(0x5342f07caa6e1dd0n);
const tiny = encoded(0x2de3a5b7d1f87e26n);
const mvs = "\u180e";
const before = "\t\f \u00a0", line = "\n\r\u2028\u2029";
const start = before + "\v", all = start + line;
const tail = line + "\u1680\u2000\u2001\u2002\u2003\u2004\u2005\u2006\u2007\u2008\u2009\u200a\u202f\u205f\u3000";
const end = start + tail;
function signed(sign) {
  const factor = sign === "-" ? -1 : 1;
  return [
    [sign,"0",factor * 0],
    [sign+"Infi","nity",factor * Infinity],
    ...(factor < 0 ? [["-12345","67890",-1234567890]] : []),
    [sign+"1234.","5678",factor * mantissa],
    [sign+"1234.","5678e90",factor * huge],
    [sign+"1234.","5678E90",factor * huge],
    [sign+"1234.","5678e-90",factor * tiny],
    [sign+"1234.","5678E-90",factor * tiny],
    ...(factor < 0 ? [["-Infi","nity",-Infinity]] : [])
  ];
}

const plans = {
  singleMVS:[[mvs,null,NaN,false,mvs]],
  spaces:[[start,tail,0],[before+line+"\v12345","67890"+end,1234567890,true],
    [all+"Infi","nity"+end,Infinity],[all+"-Infi","nity"+end,-Infinity]],
  endingMVS:[["",mvs,NaN],["12345","67890"+mvs,NaN,true],
    ["Infi","nity"+mvs,NaN],["-Infi","nity"+mvs,NaN]],
  positive:signed("+"), negative:signed("-"),
  unbounded:Array.from({length:4},()=>["Infinity",null,Infinity]),
  split:[["Infi","nity",Infinity],["Infi","nity",Infinity],["Infi","nity",Infinity],
    ["Infi","nity",Infinity,false,"10e10000"]]
};

function capture(ctx,path,spec,instrument) {
  const rows = plans[spec.kind], calls = [];
  const helper = rows.some(([,rhs])=>rhs !== null);
  assert.equal(rows.length,spec.probes,path);
  assert.equal(Object.hasOwn(ctx,"dynaString"),false,path);
  for (const [left,right,number,plus,extra] of rows) {
    if (right !== null) calls.push(["String",left,left],["String",right,right]);
    if (!plus) calls.push(["Number",left+(right ?? ""),number]);
    if (extra !== undefined) calls.push(["Number",extra,number]);
    calls.push(["sameValue",number,number]);
  }
  let cursor = 0, probes = 0;
  if (instrument) {
    for (const k of ["String","Number"]) track(ctx,k,(fn,self,args)=>{
      const observed = calls[cursor++];
      assert.ok(observed,path);
      assert.equal(observed[0],k,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],observed[1],path);
      const out = Reflect.apply(fn,self,args);
      assert.equal(out,observed[2],path);
      return out;
    });
    track(ctx.assert,"sameValue",(fn,self,args)=>{
      const observed = calls[cursor++];
      assert.ok(observed,path);
      assert.equal(observed[0],"sameValue",path);
      assert.equal(args[0],observed[1],path);
      assert.equal(args[1],observed[2],path);
      if (spec.kind === "singleMVS") {
        assert.equal(args.length,3,path);
        assert.ok(args[2].endsWith("Actual: NaN"),path);
      }
      const out = Reflect.apply(fn,self,args);
      assert.equal(out,undefined,path);
      probes++;
      return out;
    });
  }
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(Object.hasOwn(ctx,"dynaString"),helper,path);
    if (helper) {
      assert.equal(typeof ctx.dynaString,"function",path);
      assert.equal(ctx.dynaString.length,2,path);
      assert.equal(ctx.dynaString.name,"dynaString",path);
    }
    if (instrument) {
      assert.equal(cursor,calls.length,path);
      assert.equal(probes,spec.probes,path);
    }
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

export const numberSpelling = makeObserver(cases,monitor);
