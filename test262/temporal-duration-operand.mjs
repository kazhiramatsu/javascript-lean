import assert from "node:assert/strict";
import { Script } from "node:vm";

const site = /^test\/built-ins\/Temporal\/(Duration|Instant|PlainDate|PlainDateTime|PlainTime|PlainYearMonth|ZonedDateTime)\/(from|prototype\/(?:add|subtract))\/(blank|argument)-duration\.js$/;
const receivers = {Duration:"blank1",Instant:"instant",PlainDate:"d",PlainDateTime:"dt",PlainTime:"t",PlainYearMonth:"ym",ZonedDateTime:"dt"};
const date = ["year","month","monthCode","day","calendarId"];
const time = ["hour","minute","second","millisecond","microsecond","nanosecond"];
const fields = {
  Duration:["years","months","weeks","days","hours","minutes","seconds","milliseconds","microseconds","nanoseconds"],
  PlainDate:date, PlainDateTime:[...date,...time], PlainTime:time,
  PlainYearMonth:["year","month","monthCode","calendarId"],
  Instant:["epochNanoseconds"], ZonedDateTime:["epochNanoseconds","timeZoneId","calendarId"],
};

export function durationOperandSite(path) {
  const match = site.exec(path);
  if (!match) return;
  const [,family,method,kind] = match, op = method.split("/").at(-1);
  if (op === "from" ? family !== "Duration" : kind !== "blank") return;
  const operand = kind === "argument" ? "orig" : family === "Duration" && op !== "from" ? "blank2" : "blank";
  const epoch = family === "Instant" || family === "ZonedDateTime";
  return {family,op,operand,epoch,profile:epoch ? "temporalDurationOperand" : "temporalDurationOperandHelper"};
}

export function observeDurationOperand(row,script,original,ctx) {
  const {path} = row, {family,op,operand} = durationOperandSite(path);
  const member = op !== "from", receiver = member ? receivers[family] : operand;
  const saved = new Script("["+receiver+","+operand+",result]");
  const snapshot = (x,f) => fields[f].map(key => x[key]);
  function inspect(realm) {
    const [input,arg,out] = saved.runInContext(realm,{timeout:1000});
    assert.equal(Object.getPrototypeOf(arg),realm.Temporal.Duration.prototype,path);
    assert.equal(Object.getPrototypeOf(out),realm.Temporal[family].prototype,path);
    assert.equal(Object.getPrototypeOf(input),Object.getPrototypeOf(out),path);
    assert.equal(input !== arg,member,path);
    assert.notEqual(out,input,path);
    assert.notEqual(out,arg,path);
    assert.deepEqual(snapshot(input,family),snapshot(out,family),path);
    if (operand !== "orig") assert.equal(arg.blank,true,path);
    return {input,arg,out};
  }
  const first = inspect(original);
  const ctor = ctx.Temporal[family], owner = member ? ctor.prototype : ctor;
  let called = 0, target, argument, value;
  owner[op] = new Proxy(owner[op],{apply(fn,self,args) {
    assert.equal(++called,1,path);
    assert.equal(args.length,1,path);
    argument = args[0];
    target = member ? self : argument;
    if (!member) assert.equal(self,ctor,path);
    const before = snapshot(target,family), units = snapshot(argument,"Duration");
    value = Reflect.apply(fn,self,args);
    assert.deepEqual(snapshot(target,family),before,path);
    assert.deepEqual(snapshot(argument,"Duration"),units,path);
    return value;
  }});
  script.runInContext(ctx,{timeout:1000});
  const second = inspect(ctx);
  assert.equal(called,1,path);
  assert.equal(second.input,target,path);
  assert.equal(second.arg,argument,path);
  assert.equal(second.out,value,path);
  assert.notEqual(first.out,second.out,path);
  assert.deepEqual(snapshot(first.out,family),snapshot(second.out,family),path);
}
