import assert from "node:assert/strict";
import {Script} from "node:vm";
import {hookNumberUnit} from "./intl-number-unit.mjs";
const files=new Map([
  ["test/intl402/Array/prototype/toLocaleString/invoke-element-tolocalestring.js","6841d819ae2d7e82634c9ac53ce8780bd7ac086269e8f5c6cff0253c1cd12bf2"]
]);

export const intlArrayInvokeSite=path=>files.has(path);
export function intlArrayInvokeMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,"intlArrayInvoke",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],["compareArray.js"],["assert.js","sta.js","compareArray.js"],["sloppy","strict"]],path);
}

export function traceIntlArrayInvoke(ctx,script,path) {
  assert.ok(files.has(path),path);
  const undo=[], seen=new Set(), assertions=[], comparisons=[];
  function fresh(obj,proto) {
    assert.equal(Object.getPrototypeOf(obj),proto,path);
    assert.ok(!seen.has(obj),path);
    seen.add(obj);
  }
  function items(actual,expected) {
    assert.equal(actual.length,expected.length,path);
    for(const [k,x] of expected.entries()) {
      assert.ok(Object.hasOwn(actual,k),path);
      assert.equal(actual[k],x,path);
    }
  }
  let index=0, phase="idle", unique, current, actual;
  const checkSpy="must invoke element toLocaleString with expected arguments when provided ";
  try {
    hookNumberUnit(undo,ctx.Array.prototype,"toLocaleString",{
      apply(fn,self,args) {
        assert.equal(phase,"idle",path);
        assert.ok(index<24,path);
        const group=Math.floor(index/8);
        fresh(self,ctx.Array.prototype);
        assert.equal(self.length,1,path);
        assert.ok(Object.hasOwn(self,0),path);
        actual=Array.from(args);
        if(group<2) {
          assert.equal(self[0],group===0?undefined:null,path);
          phase="skip";
        } else {
          phase="call";
          const spy=self[0];
          fresh(spy,ctx.Object.prototype);
          assert.deepEqual(Reflect.ownKeys(spy),["toLocaleString"],path);
          hookNumberUnit(undo,spy,"toLocaleString",{
            apply(method,receiver,received) {
              assert.equal(phase,"call",path);
              assert.equal(receiver,spy,path);
              items(received,[actual[0],actual[1]]);
              phase="compare";
              const value=Reflect.apply(method,receiver,received);
              assert.equal(phase,"compared",path);
              assert.equal(value,"ok",path);
              phase="called";
              return value;
            }
          },path);
        }
        for(const x of args) if(x!==null && typeof x==="object") {
          if(!unique) {
            unique=x;
            fresh(unique,ctx.Object.prototype);
            hookNumberUnit(undo,unique,"toString",{apply(){assert.fail("Locale coercion "+path);}},path);
          }
          assert.equal(x,unique,path);
        }
        current=Reflect.apply(fn,self,args);
        assert.equal(phase,group===2?"called":"skip",path);
        assert.equal(current,group===2?"ok":"",path);
        phase="result";
        return current;
      }
    },path);
    hookNumberUnit(undo,ctx.assert,"compareArray",{
      apply(fn,self,args) {
        assert.equal(phase,"compare",path);
        assert.equal(args.length,3,path);
        fresh(args[0],ctx.Array.prototype);
        fresh(args[1],ctx.Array.prototype);
        for(const a of [args[0],args[1]]) items(a,[actual[0],actual[1]]);
        comparisons.push(Array.from(args));
        const out=Reflect.apply(fn,self,args);
        phase="compared";
        return out;
      }
    },path);
    hookNumberUnit(undo,ctx.assert,"sameValue",{
      apply(fn,self,args) {
        assert.equal(phase,"result",path);
        assert.equal(args.length,index<16?3:2,path);
        assert.equal(args[0],current,path);
        assert.equal(args[1],current,path);
        assertions.push([actual,args[2]]);
        const out=Reflect.apply(fn,self,args);
        index++;
        phase="idle";
        return out;
      }
    },path);
    assert.equal(script.runInContext(ctx,{timeout:3500}),undefined,path);
    assert.equal(phase,"idle",path);
    assert.equal(index,24,path);
    assert.equal(comparisons.length,8,path);
    const [sentinel,rows]=new Script("[unique,testCases]").runInContext(ctx,{timeout:1000});
    assert.equal(sentinel,unique,path);
    const table=[[],[undefined],["ar"],[unique],[undefined,unique],["zh",unique],
      [unique,unique],[unique,unique,unique]];
    fresh(rows,ctx.Array.prototype);
    assert.equal(rows.length,8,path);
    for(const [i,xs] of table.entries()) {
      const row=rows[i];
      fresh(row,ctx.Object.prototype);
      fresh(row.args,ctx.Array.prototype);
      items(row.args,xs);
      assert.equal(typeof row.label,"string",path);
      for(const j of [0,8,16]) items(assertions[i+j][0],xs);
      assert.equal(assertions[i][1],"must skip undefined elements when provided "+row.label,path);
      assert.equal(assertions[i+8][1],"must skip null elements when provided "+row.label,path);
      assert.equal(comparisons[i][1],row.expectedArgs,path);
      assert.equal(comparisons[i][2],checkSpy+row.label,path);
    }
    return index;
  } finally {
    for(const restore of undo) restore();
  }
}
