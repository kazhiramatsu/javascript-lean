import assert from "node:assert/strict";
import { Script } from "node:vm";

const pathPattern = /^test\/built-ins\/Temporal\/(Duration|Instant|PlainDateTime|PlainTime|ZonedDateTime)\/prototype\/toString\/fractionalseconddigits-wrong-type\.js$/;
export function displayCoercionSite(path) {
  const match = pathPattern.exec(path);
  if (match) return {profile:"temporalDisplayCoercion",family:match[1],features:["Temporal"]};
}

export function observeDisplayCoercion({path},script,ctx) {
  const {family}=displayCoercionSite(path);
  const lookup=expr=>new Script(expr).runInContext(ctx,{timeout:1000});
  const {Temporal:T,assert:A,TemporalHelpers:H,Object:O,TypeError:E,RangeError:R} =
    lookup("({Temporal,assert,TemporalHelpers,Object,TypeError,RangeError})");
  const key="fractionalSecondDigits", proto=T[family].prototype;
  const trace=["get fractionalSecondDigits.toString","call fractionalSecondDigits.toString"];
  const errors=new Set(), bags=new Set(), types=[R,R,R,E,R,R];
  let calls=0, thrown=0, values=0, comparisons=0, observer, log, receiver, result;
  H.toPrimitiveObserver=new Proxy(H.toPrimitiveObserver,{
    apply(fn,self,args) {
      assert.equal(self,H,path);
      assert.deepEqual([calls,thrown,observer],[6,6,undefined],path);
      assert.equal(args.length,3,path);
      const [actual,value,label]=args;
      assert.ok(Array.isArray(actual) && actual.length===0,path);
      assert.deepEqual([value,label],["auto",key],path);
      log=actual;
      observer=Reflect.apply(fn,self,args);
      return observer;
    },
  });
  A.throws=new Proxy(A.throws,{
    apply(fn,self,args) {
      assert.equal(calls,thrown,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],types[thrown],path);
      const out=Reflect.apply(fn,self,args);
      assert.equal(calls,++thrown,path);
      assert.equal(errors.size,thrown,path);
      return out;
    },
  });
  proto.toString=new Proxy(proto.toString,{
    apply(fn,self,args) {
      const i=calls++;
      assert.ok(i<=6 && i===thrown,path);
      if (i===0) receiver=self;
      assert.equal(self,receiver,path);
      assert.equal(Object.getPrototypeOf(self),proto,path);
      assert.equal(args.length,1,path);
      const [bag]=args;
      assert.ok(!bags.has(bag),path);
      bags.add(bag);
      assert.equal(Object.getPrototypeOf(bag),O.prototype,path);
      assert.deepEqual(Reflect.ownKeys(bag),[key],path);
      const value=bag[key];
      if (i===3) {
        assert.equal(typeof value,"symbol",path);
        assert.equal(value.description,undefined,path);
      } else if (i===5) {
        assert.equal(Object.getPrototypeOf(value),O.prototype,path);
        assert.deepEqual(Reflect.ownKeys(value),[],path);
      } else assert.equal(value,[null,true,false,,2n,,observer][i],path);
      if (i===6) {
        assert.ok(observer && log.length===0,path);
        result=Reflect.apply(fn,self,args);
        assert.equal(typeof result,"string",path);
        assert.deepEqual(Array.from(log),trace,path);
        return result;
      }
      let err;
      try { Reflect.apply(fn,self,args); } catch(e) { err=e; }
      assert.ok(err && err.constructor===types[i] && !errors.has(err),path);
      errors.add(err);
      throw err;
    },
  });
  A.sameValue=new Proxy(A.sameValue,{
    apply(fn,self,args) {
      assert.equal(calls,7,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],result,path);
      assert.equal(args[1],result,path);
      values++;
      return Reflect.apply(fn,self,args);
    },
  });
  A.compareArray=new Proxy(A.compareArray,{
    apply(fn,self,args) {
      assert.equal(values,1,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],log,path);
      assert.notEqual(args[1],log,path);
      for (const a of args.slice(0,2)) assert.deepEqual(Array.from(a),trace,path);
      comparisons++;
      return Reflect.apply(fn,self,args);
    },
  });
  assert.equal(script.runInContext(ctx,{timeout:2200}),undefined,path);
  assert.deepEqual([calls,thrown,values,comparisons,bags.size],[7,6,1,1,7],path);
  assert.equal(lookup("result"),result,path);
  assert.equal(lookup("observer"),observer,path);
  assert.equal(lookup("actual"),log,path);
  assert.equal(lookup(({Duration:"duration",Instant:"instant",PlainTime:"time"})[family]??"datetime"),receiver,path);
}
