import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";
import { hookNumberUnit } from "./intl-number-unit.mjs";
import { dateOptionKeys, intlDateOffsetMetadata } from "./intl-date-offset.mjs";

const affected="test/intl402/DateTimeFormat/offset-timezone-no-unicode-minus-sign.js";
export const intlDateOffsetDifferenceSite=path=>path===affected;
export function intlDateOffsetDifferenceMetadata(row,profile) {
  assert.equal(profile,"intlDateOffsetDifference",row.path);
  assert.ok(intlDateOffsetDifferenceSite(row.path),row.path);
  intlDateOffsetMetadata(row,"intlDateOffset");
}
export const intlDateOffsetDifferenceMessage=
  "Expected a RangeError to be thrown but no exception was thrown at all";

// The first three are the three entries in the pinned source. No negative
// zero is present in the script. The last three are independent controls.
const trials=[
  ["\u22120900","-09:00"],["\u221210:00","-10:00"],["\u221205","-05:00"],
  ["\u22120000","+00:00"],["\u221200:00","+00:00"],["\u221200","+00:00"]
];
const sourceIDs=trials.slice(0,3).map(([id])=>id);
const resultKeys=["locale","calendar","numberingSystem","timeZone","year","month","day"];

function problem(e) {
  return {name:e?.constructor?.name,message:e?.message};
}

// Observe the full ordered data-property list, not just the timeZone getter.
// The clock and current default timezone do not participate in the result.
function result(ctx,formatter,proto) {
  const options=Reflect.apply(proto.resolvedOptions,formatter,[]);
  const keys=Reflect.ownKeys(options);
  const pairs=keys.map(k=>[String(k),options[k]]);
  return {
    timeZone:options.timeZone,pairs,
    ordinary:Object.getPrototypeOf(formatter)===proto&&Object.getPrototypeOf(options)===ctx.Object.prototype,
    fresh:keys.every(k=>{
      const d=Object.getOwnPropertyDescriptor(options,k);
      return Object.hasOwn(d,"value")&&d.enumerable&&d.writable&&d.configurable;
    })
  };
}

function traceBag(bag,keys) {
  return new Proxy(bag,{get(o,k,r){ keys.push(String(k)); return Reflect.get(o,k,r); }});
}

// Only the independent probes reach the non-initial entries. Compare each
// U+2212 input with its ASCII counterpart, uninstrumented and instrumented.
// Gather every result before checking, for actionable CI diagnostics.
export function intlDateOffsetObservations(ctx) {
  const D=ctx.Intl.DateTimeFormat;
  const observations=[];
  for(const [id] of trials) for(const input of [id,"-"+id.slice(1)]) {
    for(const traced of [false,true]) {
      const keys=[],bag=new ctx.Object();
      bag.timeZone=input;
      const event={input,traced,keys};
      try {
        const f=Reflect.construct(D,["en",traced?traceBag(bag,keys):bag]);
        event.result=result(ctx,f,D.prototype);
      } catch(e) { event.threw=problem(e); }
      observations.push(event);
    }
  }
  return observations;
}

function validate(observations) {
  assert.equal(observations.length,4*trials.length);
  for(let i=0;i<trials.length;i++) {
    const [id,expected]=trials[i];
    const block=observations.slice(4*i,4*i+4);
    for(const [n,x] of block.entries()) {
      assert.equal(x.input,n<2?id:"-"+id.slice(1));
      assert.equal(x.traced,n%2===1);
      assert.deepEqual(x.keys,x.traced?dateOptionKeys:[]);
      assert.equal(x.threw,undefined);
      assert.equal(x.result.timeZone,expected);
      assert.equal(x.result.ordinary,true);
      assert.equal(x.result.fresh,true);
      assert.deepEqual(x.result.pairs.map(([k])=>k),resultKeys);
      assert.deepEqual(x.result,block[2].result);
    }
  }
}

// The failure of the original script must come from its first assert.throws.
// Never continue the script past that assertion to collect additional rows.
export function observeIntlDateOffsetDifference(row,source,harness,mode) {
  const {path}=row;
  intlDateOffsetDifferenceMetadata(row,"intlDateOffsetDifference");
  assert.equal(sha256(source),row.sha256,path);
  assert.ok(row.modes.includes(mode),path);
  const script=new Script((mode==="strict"?'"use strict";\n':"")+source,{filename:path});
  const fresh=()=>{
    const ctx=scriptContext({codeGeneration:{strings:false,wasm:false}});
    for(const file of row.harness)
      new Script(harness.get(file),{filename:"harness/"+file}).runInContext(ctx,{timeout:1000});
    return ctx;
  };
  const evidence={mode,engine:process.version,events:[],keys:[]};
  function run(ctx,where) {
    try { script.runInContext(ctx,{timeout:2500}); }
    catch(e) {
      evidence[where]=problem(e);
      assert.equal(Object.getPrototypeOf(e),ctx.Test262Error.prototype);
      assert.equal(e.message,intlDateOffsetDifferenceMessage);
      return e;
    }
    assert.fail("Expected a Test262Error in "+where);
  }
  const undo=[];
  try {
    run(fresh(),"ordinary");
    evidence.probes=intlDateOffsetObservations(fresh());
    const ctx=fresh(), proto=ctx.Intl.DateTimeFormat.prototype;
    let failure;
    hookNumberUnit(undo,ctx.Array.prototype,"forEach",{
      apply(fn,self,args) {
        assert.equal(Object.getPrototypeOf(self),ctx.Array.prototype);
        assert.equal(args.length,1);
        assert.equal(typeof args[0],"function");
        evidence.ids=Array.from(self);
        assert.deepEqual(evidence.ids,sourceIDs);
        evidence.events.push("forEach");
        return Reflect.apply(fn,self,args);
      }
    },path);
    hookNumberUnit(undo,ctx.assert,"throws",{
      apply(fn,self,args) {
        assert.equal(args.length,2);
        assert.equal(args[0],ctx.RangeError);
        assert.equal(typeof args[1],"function");
        evidence.events.push("assert.throws");
        try { return Reflect.apply(fn,self,args); }
        catch(e) { failure=e; evidence.events.push("throw"); throw e; }
      }
    },path);
    hookNumberUnit(undo,ctx.Intl,"DateTimeFormat",{
      construct(fn,args,target) {
        evidence.events.push("construct");
        assert.equal(target,ctx.Intl.DateTimeFormat);
        assert.equal(args.length,2);
        assert.equal(args[0],"en");
        assert.equal(Object.getPrototypeOf(args[1]),ctx.Object.prototype);
        assert.deepEqual(Reflect.ownKeys(args[1]),["timeZone"]);
        assert.deepEqual(Object.getOwnPropertyDescriptor(args[1],"timeZone"),{
          value:sourceIDs[0],writable:true,enumerable:true,configurable:true
        });
        const formatter=Reflect.construct(fn,["en",traceBag(args[1],evidence.keys)],target);
        evidence.first=result(ctx,formatter,proto);
        evidence.events.push("return");
        return formatter;
      }
    },path);
    const thrown=run(ctx,"observed");
    assert.equal(thrown,failure);
    assert.deepEqual(evidence.events,["forEach","assert.throws","construct","return","throw"]);
    assert.deepEqual(evidence.keys,dateOptionKeys);
    validate(evidence.probes);
    assert.deepEqual(evidence.first,evidence.probes[0].result);
    return 1;
  } catch(e) {
    throw new Error("Unexpected Intl.DateTimeFormat minus-sign observations "+
      JSON.stringify({...evidence,check:problem(e)}),{cause:e});
  } finally {
    for(const restore of undo) restore();
  }
}
