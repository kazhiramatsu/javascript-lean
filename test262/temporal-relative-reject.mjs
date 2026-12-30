import assert from "node:assert/strict";
import {Script} from "node:vm";

const route=/^test\/built-ins\/Temporal\/Duration\/(prototype\/)?(round|total|compare)\/([\w-]+)\.js$/;
const rows={
  "relativeto-argument-propertybag-calendar-invalid-iso-string":["","notacal"],
  "relativeto-argument-string-calendar-invalid-iso-string":["","1997-12-04[u-ca=notacal]",
    "1997-12-04[u-ca=11111111]","1997-12-04[u-ca=1111-11-11]"],
  "relativeto-no-fractional-minutes-hours":["2025-04-03T05:07.123","2025-04-03T12.5"],
  "relativeto-string-invalid":["bad string","15:30:45.123456","iso8601","UTC","P1YT1H",
    "2019-11-01T00:00Z","2025-01-01T00:00:00+00:0000"],
  "year-zero":["-000000-11-04T00:00"]
};

export function relativeRejectSite(path) {
  const m=route.exec(path);
  if (!m) return;
  const [,proto,group,name]=m;
  if (!!proto!==(group!=="compare") || !Object.hasOwn(rows,name)) return;
  const features=["Temporal"], zero=name==="year-zero", each=name==="relativeto-string-invalid";
  if (zero && proto) features.push("arrow-function");
  // The round test with forEach actually calls total.
  const op=each && group==="round"?"total":group;
  const expected=zero && group==="compare"?["-000000-11-01"]:rows[name];
  const unit=zero?(op==="round"?"years":"days"):"months";
  return {profile:"temporalRelativeReject",features,op,expected,unit,
    calendar:name.startsWith("relativeto-argument-propertybag"),alias:each};
}

// A fresh trace accompanies the original run. Access to the nested calendar
// terminates field conversion, including when the duration inputs are equal.
export function observeRelativeReject({path},script,ctx) {
  const {op,expected,calendar,unit,alias}=relativeRejectSite(path);
  const {Duration:D,assert:A,RangeError:R,Object:O}=
    new Script("({Duration:Temporal.Duration,assert,RangeError,Object})").runInContext(ctx,{timeout:1000});
  const comparing=op==="compare", owner=comparing?D:D.prototype;
  let index=0,phase="assert",left,right;
  const errors=new Set(),fresh=new Set(),inputs=new Map();
  function stable(x) {
    assert.equal(Object.getPrototypeOf(x),D.prototype,path);
    if (inputs.has(x)) assert.equal(x.toString(),inputs.get(x),path);
    else inputs.set(x,x.toString());
  }
  function check(x,keys) {
    assert.equal(Object.getPrototypeOf(x),O.prototype,path);
    assert.ok(!fresh.has(x),path);
    fresh.add(x);
    assert.deepEqual(Reflect.ownKeys(x),keys,path);
    for (const key of keys) {
      const d=Object.getOwnPropertyDescriptor(x,key);
      assert.ok(d.enumerable && d.configurable && d.writable,path);
    }
  }
  owner[op]=new Proxy(owner[op],{
    apply(fn,self,args) {
      assert.equal(phase,"call",path);
      assert.equal(args.length,comparing?3:1,path);
      left??=comparing?args[0]:self;
      assert.equal(comparing?args[0]:self,left,path);
      stable(left);
      if (comparing) {
        assert.equal(self,D,path);
        right??=args[1];
        assert.equal(args[1],right,path);
        assert.equal(right===left,alias,path);
        stable(right);
      }
      const id=args.length-1,bag=args[id],reads=[];
      const k=op==="round"?"largestUnit":"unit";
      check(bag,comparing?["relativeTo"]:[k,"relativeTo"]);
      if (!comparing) assert.equal(bag[k],unit,path);
      const value=bag.relativeTo;
      if (calendar) {
        check(value,["year","monthCode","day","calendar"]);
        assert.deepEqual({...value},{year:2019,monthCode:"M11",day:1,calendar:expected[index]},path);
      } else assert.equal(value,expected[index],path);
      args[id]=new Proxy(bag,{get(o,key,r) {
        reads.push(key);
        const arg=Reflect.get(o,key,r);
        if (key!=="relativeTo" || !calendar) return arg;
        return new Proxy(arg,{get(t,k,a) {
          reads.push("relativeTo."+k);
          return Reflect.get(t,k,a);
        }});
      }});
      try {
        Reflect.apply(fn,self,args);
      } catch (error) {
        assert.equal(Object.getPrototypeOf(error),R.prototype,path);
        assert.equal(error.constructor,R,path);
        assert.ok(!errors.has(error),path);
        const want=op==="round"?["largestUnit","relativeTo"]:["relativeTo"];
        if (calendar) want.push("relativeTo.calendar");
        assert.deepEqual(reads,want,path);
        errors.add(error);
        phase="threw";
        throw error;
      }
      assert.fail(path);
    }
  });
  A.throws=new Proxy(A.throws,{
    apply(test,self,args) {
      assert.equal(phase,"assert",path);
      assert.ok(index<expected.length,path);
      assert.equal(self,A,path);
      assert.equal(args[0],R,path);
      assert.equal(typeof args[1],"function",path);
      phase="call";
      const result=Reflect.apply(test,self,args);
      assert.equal(phase,"threw",path);
      phase="assert";
      ++index;
      return result;
    }
  });
  assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
  assert.deepEqual([index,errors.size,phase],[expected.length,expected.length,"assert"],path);
  assert.equal(inputs.size,comparing && !alias?2:1,path);
  for (const [x,value] of inputs) assert.equal(x.toString(),value,path);
}
