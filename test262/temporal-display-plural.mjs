import assert from "node:assert/strict";
import { Script } from "node:vm";

const request = /^test\/built-ins\/Temporal\/(Duration|Instant|PlainDateTime|PlainTime|ZonedDateTime)\/prototype\/toString\/smallestunit-plurals-accepted\.js$/;
export function displayPluralSite(path) {
  const match = request.exec(path);
  if (match) return {family:match[1],features:["Temporal"],profile:"temporalDisplayPlural"};
}

// The original Script is executed separately in an unmodified realm.
export function observeDisplayPlural({path},script,ctx) {
  const {family} = displayPluralSite(path);
  const capture = expr => new Script(expr).runInContext(ctx,{timeout:1000});
  const {Temporal:T,TemporalHelpers:H,assert:A,Object:O} = capture("({Temporal,TemporalHelpers,assert,Object})");
  const proto = T[family].prototype;
  const names = ["minute","second","millisecond","microsecond","nanosecond"].slice(family==="Duration"?1:0);
  let receiver, units, helper = 0, seen = 0;
  const answers = [], bags = new Set();
  H.checkPluralUnitsAccepted = new Proxy(H.checkPluralUnitsAccepted,{
    apply(fn,self,args) {
      assert.equal(self,H,path);
      assert.equal(args.length,2,path);
      assert.equal(typeof args[0],"function",path);
      units = args[1];
      assert.deepEqual([...units],names,path);
      helper++;
      return Reflect.apply(fn,self,args);
    }
  });
  proto.toString = new Proxy(proto.toString,{
    apply(fn,self,args) {
      assert.equal(helper,1,path);
      assert.equal(Object.getPrototypeOf(self),proto,path);
      if (!receiver) receiver = self;
      assert.equal(self,receiver,path);
      assert.equal(args.length,1,path);
      const opt = args[0];
      assert.equal(Object.getPrototypeOf(opt),O.prototype,path);
      assert.deepEqual(Reflect.ownKeys(opt),["smallestUnit"],path);
      assert.ok(!bags.has(opt),path);
      bags.add(opt);
      assert.equal(opt.smallestUnit,names[seen]+(answers.length%2?"s":""),path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(typeof result,"string",path);
      answers.push(result);
      return result;
    }
  });
  A.sameValue = new Proxy(A.sameValue,{
    apply(fn,self,args) {
      assert.equal(args.length,2,path);
      assert.equal(answers.length,2*seen+2,path);
      assert.equal(answers[2*seen],args[1],path);
      assert.equal(answers[2*seen+1],args[0],path);
      assert.equal(args[0],args[1],path);
      seen++;
      return Reflect.apply(fn,self,args);
    }
  });
  assert.equal(script.runInContext(ctx,{timeout:1600}),undefined,path);
  assert.equal(units,capture("validUnits"),path);
  assert.deepEqual([...units],names,path);
  assert.equal(receiver,capture(({Duration:"duration",Instant:"instant",PlainTime:"time"})[family] ?? "datetime"),path);
  assert.deepEqual([helper,seen,bags.size],[1,names.length,2*names.length],path);
}
