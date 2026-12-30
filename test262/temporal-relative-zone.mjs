import assert from "node:assert/strict";
import {Script} from "node:vm";

const route=/^test\/built-ins\/Temporal\/Duration\/(prototype\/)?(round|total|compare)\/relativeto-propertybag-timezone-string(?:-(datetime|leap-second|year-zero))?\.js$/;
const fields=["calendar","day","hour","microsecond","millisecond","minute",
  "month","monthCode","nanosecond","offset","second","timeZone"];

export function relativeZoneSite(path) {
  const match=route.exec(path);
  if (!match) return;
  const [,proto,op,kind]=match;
  if (!!proto!==(op!=="compare")) return;
  const features=["Temporal"];
  if (kind==="year-zero") features.push("arrow-function");
  return {profile:"temporalRelativeZone",features,op,kind};
}

function schedule(kind) {
  switch (kind) {
    case "datetime": return [...Array(21).fill(false),...Array(14).fill(true)];
    case "leap-second": return [true,false];
    case "year-zero": return [false,false];
    default: return [true,true];
  }
}

// The original runs unmodified. This second run also checks normal values
// discarded by the Script and the failure boundary of each nested read.
export function observeRelativeZone({path},script,ctx) {
  const {op,kind}=relativeZoneSite(path),expected=schedule(kind);
  const {Duration:D,assert:A,RangeError:R,Object:O}=
    new Script("({Duration:Temporal.Duration,assert,RangeError,Object})").runInContext(ctx,{timeout:1000});
  const comparing=op==="compare",owner=comparing?D:D.prototype;
  const errors=new Set(),seen=new Set(),inputs=new Map();
  let index=0,receiver,phase="ready";
  function fresh(value,proto) {
    assert.equal(Object.getPrototypeOf(value),proto,path);
    assert.ok(!seen.has(value),path);
    seen.add(value);
  }
  function duration(value,formatted) {
    fresh(value,D.prototype);
    assert.equal(value.toString(),formatted,path);
    inputs.set(value,formatted);
  }
  function literal(value,keys) {
    fresh(value,O.prototype);
    assert.deepEqual(Reflect.ownKeys(value),keys,path);
    for (const key of keys) {
      const d=Object.getOwnPropertyDescriptor(value,key);
      assert.ok(d.enumerable && d.configurable && d.writable,path);
    }
  }
  owner[op]=new Proxy(owner[op],{
    apply(fn,self,args) {
      assert.ok(index<expected.length,path);
      const normal=expected[index++];
      assert.equal(phase,normal?"ready":"call",path);
      assert.equal(args.length,comparing?3:1,path);
      if (comparing) {
        assert.equal(self,D,path);
        duration(args[0],"P1Y");
        duration(args[1],"PT0S");
      } else if (!receiver) {
        duration(self,"P1Y");
        receiver=self;
      } else assert.equal(self,receiver,path);
      const id=args.length-1,options=args[id],bag=options.relativeTo;
      const unit=op==="round"?"largestUnit":"unit";
      literal(options,comparing?["relativeTo"]:[unit,"relativeTo"]);
      if (!comparing) assert.equal(options[unit],"months",path);
      literal(bag,["year","month","day","timeZone"]);
      assert.deepEqual([bag.year,bag.month,bag.day,typeof bag.timeZone],[2000,5,2,"string"],path);
      const reads=[],want=op==="round"?["largestUnit","relativeTo"]:["relativeTo"];
      want.push(...fields.map(x=>"relativeTo."+x));
      if (normal) {
        want.push("relativeTo.year");
        if (op==="round") want.push("roundingIncrement","roundingMode","smallestUnit");
        if (op==="total") want.push("unit");
      }
      args[id]=new Proxy(options,{get(o,key,r) {
        reads.push(key);
        const value=Reflect.get(o,key,r);
        if (key!=="relativeTo") return value;
        return new Proxy(value,{get(b,k,a) {
          reads.push("relativeTo."+k);
          return Reflect.get(b,k,a);
        }});
      }});
      let value;
      try {
        value=Reflect.apply(fn,self,args);
      } catch (error) {
        assert.equal(normal,false,path);
        fresh(error,R.prototype);
        assert.equal(error.constructor,R,path);
        assert.deepEqual(reads,want,path);
        errors.add(error);
        phase="threw";
        throw error;
      }
      assert.equal(normal,true,path);
      assert.deepEqual(reads,want,path);
      if (op==="round") duration(value,"P12M");
      else assert.equal(value,comparing?1:12,path);
      return value;
    }
  });
  A.throws=new Proxy(A.throws,{
    apply(test,self,args) {
      assert.equal(phase,"ready",path);
      assert.equal(expected[index],false,path);
      assert.equal(self,A,path);
      assert.equal(args[0],R,path);
      assert.equal(typeof args[1],"function",path);
      const before=index;
      phase="call";
      const value=Reflect.apply(test,self,args);
      assert.deepEqual([index,phase],[before+1,"threw"],path);
      phase="ready";
      return value;
    }
  });
  assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
  assert.deepEqual([index,errors.size,phase],[expected.length,expected.filter(v=>!v).length,"ready"],path);
  for (const [value,formatted] of inputs) assert.equal(value.toString(),formatted,path);
}
