import assert from "node:assert/strict";
import {clockMessage,clockRows,dateOptions,preflightClock,traceClock} from "./intl-subsecond.mjs";

const paths=new Map([
  ["test/intl402/DateTimeFormat/prototype/formatRange/fractionalSecondDigits.js","2a07ddcb87ba1e1eb60ca42f8fe281bd7475011184b98f5b6ad331d60f73c479"],
  ["test/intl402/DateTimeFormat/prototype/formatRangeToParts/fractionalSecondDigits.js","13dd324665f7abb6708ae637bc3d327c3151d697e3f719b959c8ec364bcd2f89"]
]);
export const intlSubsecondRangeSite=path=>paths.has(path);
export const intlSubsecondRangeProfile=path=>paths.has(path)?"intlSubsecondRange":undefined;
export function intlSubsecondRangeMetadata(row,profile) {
  const {path}=row;
  assert.ok(paths.has(path),path);
  assert.equal(profile,intlSubsecondRangeProfile(path),path);
  assert.equal(paths.get(path),row.sha256,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.DateTimeFormat-fractionalSecondDigits","Intl.DateTimeFormat-formatRange"],
      [],["assert.js","sta.js"],["sloppy","strict"]],path);
}

const keys=["type","value","source"], epoch=[86400000,31622400000];
const flags=value=>({value,writable:true,enumerable:true,configurable:true});
function rows(ctx,path,parts,seen) {
  assert.ok(Array.isArray(parts),path);
  assert.equal(Object.getPrototypeOf(parts),ctx.Array.prototype,path);
  function visit(v) {
    if(!seen) return;
    assert.ok(!seen.has(v),path);
    seen.add(v);
  }
  visit(parts);
  return Array.from(parts,p=>{
    visit(p);
    assert.equal(Object.getPrototypeOf(p),ctx.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(p),keys,path);
    return keys.map(k=>{
      assert.equal(typeof p[k],"string",path);
      assert.deepEqual(Object.getOwnPropertyDescriptor(p,k),flags(p[k]),path);
      return p[k];
    });
  });
}
const shared=p=>p[0]==="literal"&&p[2]==="shared";
const mark=(ps,origin)=>ps.map(p=>[...p,origin]);

function separator(ctx,path) {
  const probe=new ctx.Intl.DateTimeFormat("en-US",{dateStyle:"short"});
  const found=rows(ctx,path,probe.formatRangeToParts(...epoch)).find(shared);
  assert.ok(found,path);
  return found[1];
}

export function preflightIntlSubsecondRange(ctx,path) {
  assert.ok(paths.has(path),path);
  preflightClock(ctx,path);
  const sep=separator(ctx,path);
  for(const n of [undefined,1,2,3]) {
    const df=new ctx.Intl.DateTimeFormat("en",dateOptions(n));
    const t=Date.UTC(2020,0,4,12,8,7,0);
    // The source requests equal seconds without fractions, and
    // *different displayed* endpoints at each explicit precision.
    // Distinct instants with an equal displayed fraction form a
    // separate diagnostic. They are never reached by either Script.
    const quantum=n===undefined?1000:10**(3-n);
    const samples=[[0,0,true],[0,250,!n],[0,1000,false],
      [quantum-1,quantum,false],[151,735,!n],[151,1135,false]];
    if(!n) samples.push([0,1,true],[0,30,true]);
    if(n>=2) samples.push([0,30,false]);
    if(n===3) samples.push([0,1,false]);
    for(const [a,b,collapse] of samples) {
      const ps=x=>Array.from(df.formatToParts(x),p=>[p.type,p.value]);
      const first=ps(t+a),last=ps(t+b);
      if(collapse) assert.deepEqual(first,last,path);
      else assert.notDeepEqual(first,last,path);
      const expected=collapse?mark(first,"shared"):[...mark(first,"startRange"),
        ["literal",sep,"shared"],...mark(last,"endRange")];
      assert.deepEqual(rows(ctx,path,df.formatRangeToParts(t+a,t+b)),expected,path);
      assert.equal(df.formatRange(t+a,t+b),expected.map(x=>x[1]).join(""),path);
    }
  }
  return sep;
}

function monitor(ctx,path,sep) {
  let probe,observed=false;
  return {
    discover(fn,args,target,fresh) {
      assert.equal(args.length,2,path);
      assert.equal(args[0],"en-US",path);
      assert.equal(Object.getPrototypeOf(args[1]),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(args[1]),["dateStyle"],path);
      assert.deepEqual(Object.getOwnPropertyDescriptor(args[1],"dateStyle"),flags("short"),path);
      probe=fresh(Reflect.construct(fn,args,target));
      return probe;
    },
    extract(fn,self,args,fresh) {
      assert.equal(self,probe,path);
      assert.deepEqual(Array.from(args),epoch,path);
      const out=fresh(Reflect.apply(fn,self,args)), ps=rows(ctx,path,out);
      const stop=ps.findIndex(shared);
      assert.ok(stop>=0,path);
      assert.equal(ps[stop][1],sep,path);
      // Observe only this fresh result. Keep the realm's array prototype intact.
      assert.equal(Object.hasOwn(out,"find"),false,path);
      Object.defineProperty(out,"find",{configurable:true,value:new Proxy(out.find,{apply(search,t,x) {
        assert.equal(t,out,path);
        assert.equal(x.length,1,path);
        assert.ok(Reflect.deleteProperty(out,"find"),path);
        let i=0;
        const filter=new Proxy(x[0],{apply(cb,receiver,values) {
          assert.equal(receiver,undefined,path);
          assert.equal(values.length,3,path);
          assert.equal(values[0],out[i],path);
          assert.equal(values[1],i,path);
          assert.equal(values[2],out,path);
          const match=Reflect.apply(cb,receiver,values);
          assert.equal(match,shared(ps[i]),path);
          i++;
          return match;
        }});
        const actual=Reflect.apply(search,t,[filter]);
        assert.equal(actual,out[stop],path);
        assert.equal(i,stop+1,path);
        observed=true;
        return actual;
      }})});
      return out;
    },
    expectation(n,i,parts) {
      assert.equal(observed,true,path);
      const a=clockRows(n,0), b=clockRows(n,i+1);
      const ps=n===undefined&&i===0?mark(a,"shared"):
        [...mark(a,"startRange"),["literal",sep,"shared"],...mark(b,"endRange")];
      if(!parts) {
        const text=ps.map(p=>p[1]).join("");
        return [ps,[[text,text,clockMessage(n,false)]]];
      }
      const checks=[[ps.length,ps.length]];
      ps.forEach((p,k)=>p.forEach((v,j)=>checks.push([v,v,keys[j]+" for entry "+k])));
      return [ps,checks];
    },
    validate(out,ps,seen) {
      assert.deepEqual(rows(ctx,path,out,seen),ps,path);
    },
    done() { assert.equal(observed,true,path); }
  };
}

export function traceIntlSubsecondRange(ctx,script,path) {
  const sep=preflightIntlSubsecondRange(ctx,path);
  const count=traceClock(ctx,script,path,monitor(ctx,path,sep));
  assert.equal(count,path.includes("ToParts/")?238:8,path);
  return count;
}
