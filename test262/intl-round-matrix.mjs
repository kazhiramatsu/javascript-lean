import assert from "node:assert/strict";
import { preflightIntlRoundGroups, traceIntlRoundGroups } from "./intl-decimal-round.mjs";
import { hookNumberUnit } from "./intl-number-unit.mjs";

const paths=new Map([
  ["test/intl402/NumberFormat/test-option-roundingPriority-mixed-options.js","d930f0308b6807839d06bde687dd286e6724dd4829799d379ae5592e88fdbe75"]
]);
const priority=["morePrecision","lessPrecision","auto"];
const keys=["minimumSignificantDigits","maximumSignificantDigits","minimumFractionDigits","maximumFractionDigits"];
const groups=Array.from({length:42},()=>({size:6}));

export const intlRoundMatrixSite=path=>paths.has(path);
export const intlRoundMatrixProfile=path=>paths.has(path)?"intlRoundMatrix":undefined;
export function intlRoundMatrixMetadata(row,profile) {
  const {path}=row;
  assert.ok(paths.has(path),path);
  assert.equal(profile,intlRoundMatrixProfile(path),path);
  assert.equal(row.sha256,paths.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.NumberFormat-v3"],["testIntl.js"],
      ["assert.js","sta.js","testIntl.js"],["sloppy","strict"]],path);
}

export function preflightIntlRoundMatrix(ctx,path) {
  assert.ok(paths.has(path),path);
  return preflightIntlRoundGroups(ctx,path,{});
}

export function traceIntlRoundMatrix(ctx,script,path) {
  assert.ok(paths.has(path),path);
  const undo=[];
  let matrix, order, seen=0, named=0;
  const bags=new Map(), cases=new Set();
  const at=()=>path+" #"+seen;
  function own(o,k,value) {
    assert.deepEqual(Object.getOwnPropertyDescriptor(o,k),
      {value,writable:true,enumerable:true,configurable:true},at());
  }
  function options(index,bag,rows) {
    assert.equal(index,seen,at());
    assert.equal(named,1+Math.floor(index/14),at());
    const mode=priority[named-1];
    const name=order[index%14];
    const src=matrix[name], fields=Reflect.ownKeys(src);
    assert.equal(Object.getPrototypeOf(src),ctx.Object.prototype,at());
    own(matrix,name,src);
    assert.ok(fields.length>0 && fields.every(k=>keys.includes(k)),at());
    assert.deepEqual(Reflect.ownKeys(bag),[...fields,"roundingPriority","userGrouping"],at());
    for(const key of fields) {
      own(src,key,src[key]);
      own(bag,key,src[key]);
    }
    own(bag,"roundingPriority",mode);
    own(bag,"userGrouping",false);
    assert.equal("useGrouping" in bag,false,at());
    assert.equal(bags.has(bag),false,at());
    assert.notEqual(bag,src,at());
    assert.deepEqual(Reflect.ownKeys(rows),["1","2","1.5","1.625","1.75","1.875"],at());
    assert.equal(cases.has(rows),false,at());
    cases.add(rows);
    bags.set(bag,{mode,name,visits:0});
    seen++;
  }
  try {
    hookNumberUnit(undo,ctx.Object,"keys",{apply(fn,self,args) {
      assert.equal(self,ctx.Object,at());
      assert.equal(args.length,1,at());
      assert.equal(seen,named*14,at());
      const result=Reflect.apply(fn,self,args);
      if(named===0) {
        matrix=args[0];
        assert.equal(Object.getPrototypeOf(matrix),ctx.Object.prototype,at());
        order=Reflect.ownKeys(matrix);
        assert.equal(order.length,14,at());
      }
      assert.equal(args[0],matrix,at());
      assert.deepEqual(Array.from(result),order,at());
      named++;
      return result;
    }},path);
    // Observe service Gets only, leaving the helper's JSON.stringify on its ordinary object.
    hookNumberUnit(undo,ctx.Intl,"NumberFormat",{construct(fn,args,target) {
      const bag=args[1], row=bags.get(bag);
      if(!row) return Reflect.construct(fn,args,target);
      const reads=[];
      const observed=new Proxy(bag,{get(o,k,r) {
        if(["roundingPriority","useGrouping","userGrouping"].includes(k)) reads.push(k);
        return Reflect.get(o,k,r);
      }});
      const nf=Reflect.construct(fn,[args[0],observed],target);
      assert.deepEqual(reads,["roundingPriority","useGrouping"],at());
      row.visits++;
      return nf;
    }},path);
    const report=traceIntlRoundGroups(ctx,script,path,{groups,calls:groups.length,options});
    assert.equal(named,priority.length,path);
    assert.equal(bags.size,groups.length,path);
    assert.equal(cases.size,groups.length,path);
    assert.equal(seen,groups.length,path);
    for(const {visits,name,mode} of bags.values()) assert.equal(visits,20,path+" "+mode+" "+name);
    return report;
  } finally {
    for(const restore of undo) restore();
  }
}
