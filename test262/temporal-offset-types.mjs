import assert from "node:assert/strict";
import {Script} from "node:vm";

const site=/^test\/built-ins\/Temporal\/(Duration|ZonedDateTime)\/(prototype\/)?(round|total|compare|from|equals|since|until)\/(relativeto|argument)-propertybag-invalid-offset-string\.js$/;
export function offsetTypesSite(path) {
  const hit=site.exec(path);
  if (!hit) return;
  const [,family,proto,op,record]=hit;
  const relative=family==="Duration";
  if (relative!==(record==="relativeto") || !!proto!==!["from","compare"].includes(op)) return;
  if (!(relative?["round","total","compare"]:["from","compare","equals","since","until"]).includes(op)) return;
  return {profile:"temporalOffsetTypes",features:["Temporal"],family,op,relative};
}

const earlier=["calendar","day","hour","microsecond","millisecond","minute",
  "month","monthCode","nanosecond","offset"];
const modes=["use","prefer","ignore","reject"];

export function observeOffsetTypes({path},script,ctx) {
  const {family,op,relative}=offsetTypesSite(path);
  const {T,O,A,R,E}=new Script("({T:Temporal,O:Object,R:RangeError,E:TypeError,A:assert})")
    .runInContext(ctx,{timeout:1000});
  const ctor=T[family],compare=op==="compare",from=op==="from",dual=compare && !relative;
  const holder=compare || from?ctor:ctor.prototype;
  const inputs=["00:00","+0","-000:00",compare && relative?1000:0,null,true,1000n];
  if (relative) inputs.push("+00:0000");
  const width=from?9:inputs.length, count=width*(from?modes.length:dual?2:1);
  const errors=new Set(),objects=new Set(),toStringCalls=[];
  let index=0,phase="ready",last,receiver,second,object,symbol;
  if (from) O.prototype.toString=new Proxy(O.prototype.toString,{apply(fn,self,args) {
    const result=Reflect.apply(fn,self,args);
    if (result==="[object Object]" && Object.getPrototypeOf(self)===O.prototype &&
        Reflect.ownKeys(self).length===0) toStringCalls.push([self,phase]);
    return result;
  }});
  const position=()=>dual?Math.floor(index/2):index%width;
  const fault=()=>position()<3 || position()===7?R:E;
  function literal(value,keys) {
    assert.equal(Object.getPrototypeOf(value),O.prototype,path);
    assert.ok(!objects.has(value),path);
    objects.add(value);
    assert.deepEqual(Reflect.ownKeys(value),keys,path);
  }
  function check(value) {
    const i=position();
    if (!from || i<inputs.length) return assert.equal(value,inputs[i],path);
    if (i===7) {
      object??=value;
      assert.equal(value,object,path);
      assert.equal(Object.getPrototypeOf(value),O.prototype,path);
      assert.deepEqual(Reflect.ownKeys(value),[],path);
    } else {
      symbol??=value;
      assert.equal(value,symbol,path);
      assert.equal(typeof value,"symbol",path);
      assert.equal(value.description,undefined,path);
    }
  }
  holder[op]=new Proxy(holder[op],{apply(fn,self,args) {
    assert.equal(phase,"call",path);
    assert.equal(args.length,compare?(relative?3:2):from?2:1,path);
    if (compare || from) assert.equal(self,ctor,path);
    if (!from) {
      const peer=dual?args[1-index%2]:compare?args[0]:self;
      receiver??=peer;
      assert.equal(peer,receiver,path);
      assert.equal(Object.getPrototypeOf(peer),ctor.prototype,path);
      if (relative && compare) {
        second??=args[1];
        assert.equal(args[1],second,path);
        assert.deepEqual([peer.toString(),second.toString()],["P1M280D","P1M281D"],path);
      } else if (relative) assert.equal(peer.toString(),"P1YT24H",path);
      else {
        assert.equal(peer.epochNanoseconds,compare?1000000000987654321n:0n,path);
        assert.equal(peer.timeZoneId,"UTC",path);
      }
    }
    const reads=[],want=[];
    const wrap=(value,prefix="")=>new Proxy(value,{get(target,k,r) {
      reads.push(prefix+k);
      const x=Reflect.get(target,k,r);
      return k==="relativeTo"?wrap(x,"relativeTo."):x;
    }});
    const pos=dual?index%2:relative?args.length-1:0;
    const outer=args[pos],bag=relative?outer.relativeTo:outer;
    if (relative) {
      const k=op==="round"?"largestUnit":"unit";
      literal(outer,compare?["relativeTo"]:[k,"relativeTo"]);
      if (!compare) assert.equal(outer[k],op==="round"?"years":"days",path);
      if (op==="round") want.push("largestUnit");
      want.push("relativeTo");
    }
    if (from) {
      literal(args[1],["offset"]);
      assert.equal(args[1].offset,modes[Math.floor(index/width)],path);
      args[1]=wrap(args[1],"options.");
    }
    if (dual && index%2) assert.equal(bag,last,path);
    else literal(bag,["year","month","day","offset","timeZone"]);
    last=bag;
    assert.deepEqual([bag.year,bag.month,bag.day,bag.timeZone],[2021,10,28,"UTC"],path);
    check(bag.offset);
    args[pos]=wrap(outer);
    want.push(...earlier.map(k=>(relative?"relativeTo.":"")+k));
    try {
      Reflect.apply(fn,self,args);
    } catch (error) {
      assert.equal(Object.getPrototypeOf(error),fault().prototype,path);
      assert.equal(error.constructor,fault(),path);
      assert.ok(!errors.has(error),path);
      errors.add(error);
      assert.deepEqual(reads,want,path);
      phase="thrown";
      throw error;
    }
    assert.fail(path);
  }});
  A.throws=new Proxy(A.throws,{apply(fn,self,args) {
    assert.ok(index<count,path);
    assert.equal(phase,"ready",path);
    assert.equal(self,A,path);
    assert.equal(args[0],fault(),path);
    assert.equal(typeof args[1],"function",path);
    if (from && position()>=7)
      assert.ok(args[2].includes(position()===7?"[object Object]":"Symbol()"),path);
    phase="call";
    const result=Reflect.apply(fn,self,args);
    assert.equal(phase,"thrown",path);
    ++index;
    phase="ready";
    return result;
  }});
  assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
  assert.deepEqual([phase,index,errors.size],["ready",count,count],path);
  if (from) {
    assert.equal(toStringCalls.length,2*modes.length,path);
    for (const [i,[subject,when]] of toStringCalls.entries()) {
      assert.equal(subject,object,path);
      assert.equal(when,i%2?"call":"ready",path);
    }
  }
}
