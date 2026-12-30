import assert from "node:assert/strict";
import { Script } from "node:vm";

const pathShape = /^test\/built-ins\/Temporal\/(Duration|PlainDate|PlainDateTime|PlainTime|PlainMonthDay|PlainYearMonth|ZonedDateTime)\/(prototype\/)?(from|compare|add|subtract|with|toZonedDateTime)\/options-object\.js$/;
const methods = {
  Duration:["compare"],
  PlainDate:["from","add","subtract","with"],
  PlainDateTime:["from","toZonedDateTime"],
  PlainTime:["from","with"],
  PlainMonthDay:["from","with"],
  PlainYearMonth:["from","add","subtract","with"],
  ZonedDateTime:["from","add","subtract","with"]
};

export function inlineOptionsSite(path) {
  const hit = pathShape.exec(path);
  if (!hit) return;
  const [,family,member,method] = hit;
  if (!methods[family].includes(method) || !!member!==!["from","compare"].includes(method)) return;
  const helper = family!=="Duration" && family!=="ZonedDateTime" && method!=="toZonedDateTime";
  return {family,member:!!member,method,helper,features:["Temporal"],
    profile:helper?"temporalInlineOptionsHelper":"temporalInlineOptions"};
}

function optionKeys(family,method) {
  if (method==="compare") return ["relativeTo"];
  if (method==="toZonedDateTime") return ["disambiguation"];
  if (family==="ZonedDateTime" && (method==="from" || method==="with"))
    return ["disambiguation","offset","overflow"];
  return ["overflow"];
}

// The first realm runs the untouched test. Here we wrap the options
// argument at the point of invocation so a callback, writes, extra reads
// or a getter that supplies a value will invalidate the observation.
export function observeInlineOptions(row,script,ctx) {
  const {path} = row, {family,member,method,helper} = inlineOptionsSite(path);
  const C = ctx.Temporal[family], holder = member?C.prototype:C;
  const compare = method==="compare", zone = method==="toZonedDateTime";
  const output = zone ? ctx.Temporal.ZonedDateTime : C;
  const names = optionKeys(family,method);
  const values = new Set(), results = [], calls = [];
  const lexical = name => new Script(name).runInContext(ctx,{timeout:1000});
  let receiver, checks = 0;
  function fresh(value,proto) {
    assert.equal(Object.getPrototypeOf(value),proto,path);
    assert.ok(!values.has(value),path);
    values.add(value);
  }
  const report = helper?lexical("TemporalHelpers"):ctx.assert;
  const key = helper?"assert"+family:"sameValue";
  const descriptor = Object.getOwnPropertyDescriptor(holder,method);
  const original = Object.getOwnPropertyDescriptor(report,key);
  const forbidden = ()=>assert.fail(path);
  try {
    report[key] = new Proxy(original.value,{apply(fn,self,args) {
      assert.equal(self,report,path);
      assert.equal(checks+1,results.length,path);
      const v = results[checks++];
      if (helper) assert.equal(args[0],v,path);
      else {
        assert.equal(args[0],compare?v:v.epochNanoseconds,path);
        assert.equal(args[0],args[1],path);
      }
      return Reflect.apply(fn,self,args);
    }});
    holder[method] = new Proxy(descriptor.value,{apply(fn,self,args) {
      const index = calls.length;
      assert.equal(index,checks,path);
      assert.ok(index<2,path);
      if (index===0) receiver = self;
      assert.equal(self,receiver,path);
      if (member) assert.equal(Object.getPrototypeOf(self),C.prototype,path);
      else assert.equal(self,C,path);
      assert.equal(args.length,compare?3:2,path);
      const options = args.pop();
      for (const arg of args) {
        if (zone) assert.equal(arg,"UTC",path);
        else fresh(arg,ctx.Object.prototype);
      }
      const callable = index===1;
      fresh(options,callable?ctx.Function.prototype:ctx.Object.prototype);
      assert.equal(typeof options,callable?"function":"object",path);
      assert.deepEqual(Reflect.ownKeys(options),callable?["length","name"]:[],path);
      if (callable) assert.deepEqual([options.name,options.length],["",0],path);
      const reads = [];
      calls.push(reads);
      const proxy = new Proxy(options,{
        get(target,field,self) {
          reads.push(field);
          const value = Reflect.get(target,field,self);
          assert.equal(value,undefined,path);
          return value;
        },
        apply:forbidden,construct:forbidden,set:forbidden,defineProperty:forbidden,
        setPrototypeOf:forbidden,deleteProperty:forbidden,
      });
      const value = Reflect.apply(fn,self,[...args,proxy]);
      assert.deepEqual(reads,names,path);
      if (compare) assert.equal(value,0,path);
      else {
        fresh(value,output.prototype);
        assert.notEqual(value,self,path);
      }
      results.push(value);
      return value;
    }});
    assert.equal(script.runInContext(ctx,{timeout:1800}),undefined,path);
    assert.equal(checks,2,path);
    assert.deepEqual(calls,[names,names],path);
    if (!compare) assert.ok(results[0].equals(results[1]),path);
    if (member) {
      assert.equal(lexical("instance"),receiver,path);
      assert.equal(lexical("result1"),results[0],path);
      assert.equal(lexical("result2"),results[1],path);
    }
  } finally {
    Object.defineProperty(holder,method,descriptor);
    Object.defineProperty(report,key,original);
  }
}
