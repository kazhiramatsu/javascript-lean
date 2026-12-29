import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, select, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/isFinite/return-false-on-nan-or-infinities.js",{"sha256":"694ac0e4a9787aab12308d730167691419bfd832a3c690b01a0affcdda6503ce","kind":"boundary","probes":3,"profile":"numericInput","name":"isFinite"}],
  ["test/built-ins/isFinite/tonumber-operations.js",{"sha256":"21002d96858ea784b71c5f75c282a82c130a1d2eff4775ce7286fc637a89682d","kind":"coerced","probes":12,"profile":"numericInput","name":"isFinite"}],
  ["test/built-ins/isNaN/return-true-nan.js",{"sha256":"9d551cfc435c609096520f908ecf081364697cc12f244fff9d08165f32f4a723","kind":"roster","probes":9,"profile":"numericInputNaN","name":"isNaN"}],
  ["test/built-ins/isNaN/tonumber-operations.js",{"sha256":"f4e90c6de733c2002ac028b49ced28dd67a3fdedcdfb5ba5acde3f6032139721","kind":"coerced","probes":12,"profile":"numericInput","name":"isNaN"}],
]);

const core = "numericInput", nan = core+"NaN";
const guards = new Map([core,nan].map(profile => {
  const helpers = new Map(scripts), includes=[];
  if (profile === nan) {
    includes.push("nans.js");
    helpers.set("nans.js","cfc08a1415d798879d544b58e11bee1e368f7ca52e1bbf3652c77737050bc90d");
  }
  const rows = select(cases,profile);
  const profiles = new Map([[profile,{includes,modes:["sloppy","strict"],flags:[]}]]);
  return [profile,pinned(rows,profiles,helpers)];
}));

export function verifyEval(row,profile,harness) {
  return guards.get(profile)?.verifyEval(row,profile,harness) ?? false;
}

export function permitsEval(row,profile) {
  return guards.get(profile)?.permitsEval(row,profile) ?? false;
}

function capture(ctx,path,spec,instrument) {
  const {name,kind,probes}=spec;
  const boundary=kind==="boundary", roster=kind==="roster";
  const args=boundary ? [NaN,Infinity,-Infinity] : roster ? Array(9).fill(NaN)
    : ["0","","Infinity","this is not a number",true,false,[1],[Infinity],[NaN],null,undefined];
  const messages=boundary ? ["NaN","Infinity","-Infinity"]
    : roster ? args.map((_,i)=>"value on position: "+i)
    : ["'0'","the empty string","'Infinity'","string","true","false","Object [1]",
       "Object [Infinity]","Object [NaN]","null","undefined","no arg"];
  const results=boundary ? [false,false,false] : roster ? Array(9).fill(true)
    : name==="isFinite" ? [true,true,false,false,true,true,true,false,false,true,false,false]
    : [false,false,false,true,false,false,false,false,true,false,true,true];
  let checks=0,calls=0,visits=0,loops=0,active;
  const events=[];
  const watch=(holder,k,apply)=>{
    const d=Object.getOwnPropertyDescriptor(holder,k);
    Object.defineProperty(holder,k,{...d,value:new Proxy(d.value,{apply})});
  };
  if(roster) {
    assert.equal(Object.getPrototypeOf(ctx.NaNs),ctx.Array.prototype,path);
    assert.deepEqual([...ctx.NaNs],args,path);
  }
  watch(ctx.assert,"sameValue",(fn,self,xs)=>{
    assert.equal(self,ctx.assert,path);
    assert.ok(checks<probes,path);
    if(instrument) assert.equal(calls,checks+1,path);
    assert.deepEqual([...xs],[results[checks],results[checks],messages[checks]],path);
    checks++;
    return Reflect.apply(fn,self,xs);
  });
  if(instrument) {
    if(roster) watch(ctx.Array.prototype,"forEach",(fn,self,xs)=>{
      assert.equal(self,ctx.NaNs,path);
      assert.equal(xs.length,1,path);
      assert.equal(loops++,0,path);
      return Reflect.apply(fn,self,[new Proxy(xs[0],{apply(f,receiver,values) {
        assert.equal(receiver,undefined,path);
        assert.equal(visits,checks,path);
        assert.equal(values.length,3,path);
        assert.equal(values[0],NaN,path);
        assert.equal(values[1],visits++,path);
        assert.equal(values[2],self,path);
        return Reflect.apply(f,receiver,values);
      }})]);
    });
    if(kind==="coerced") {
      for(const [holder,k] of [[ctx.Object.prototype,"valueOf"],[ctx.Array.prototype,"toString"],
                              [ctx.Array.prototype,"join"]]) {
        watch(holder,k,(fn,self,xs)=>{
          if(active===undefined) return Reflect.apply(fn,self,xs);
          assert.equal(self,active,path);
          assert.equal(xs.length,0,path);
          events.push(k);
          const result=Reflect.apply(fn,self,xs);
          assert.equal(result,k==="valueOf" ? active : String(args[checks][0]),path);
          events.push("/"+k);
          return result;
        });
      }
    }
    watch(ctx,name,(fn,self,xs)=>{
      assert.equal(calls,checks,path);
      assert.ok(calls<probes,path);
      const x=args[calls];
      assert.equal(xs.length,calls<args.length ? 1 : 0,path);
      if(Array.isArray(x)) {
        active=xs[0];
        assert.equal(Object.getPrototypeOf(active),ctx.Array.prototype,path);
        assert.deepEqual([...active],x,path);
      } else assert.equal(xs[0],x,path);
      const answer=Reflect.apply(fn,self,xs);
      active=undefined;
      assert.equal(answer,results[calls++],path);
      return answer;
    });
  }
  return result=>{
    assert.equal(result,undefined,path);
    assert.equal(checks,probes,path);
    if(instrument) {
      assert.equal(calls,probes,path);
      assert.equal(loops,roster ? 1 : 0,path);
      assert.equal(visits,roster ? 9 : 0,path);
      const order=["valueOf","/valueOf","toString","join","/join","/toString"];
      assert.deepEqual(events,kind==="coerced" ? [...order,...order,...order] : [],path);
    }
  };
}
function monitor(ctx,row,mode,spec,source) {
  const guard = guards.get(spec.profile);
  guard.requireSource(row,spec,source);
  const finish = capture(ctx,row.path,spec,false);
  return result => {
    finish(result);
    guard.trace(row,mode,spec,source,other => capture(other,row.path,spec,true));
  };
}

export const numericInput = makeObserver(select(cases,core),monitor);
export const numericInputNaN = makeObserver(select(cases,nan),monitor);
