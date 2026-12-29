import assert from "node:assert/strict";
import { Script } from "node:vm";
import { verifyDate } from "./temporal-merge.mjs";

const pattern = /^test\/intl402\/Temporal\/(PlainDate|PlainDateTime|PlainYearMonth|ZonedDateTime)\/prototype\/with\/basic-(buddhist|coptic|ethioaa|ethiopic|gregory|hebrew|indian|islamic-civil|islamic-tbla|islamic-umalqura|japanese|persian|roc)\.js$/;
export const isChain = path => pattern.test(path);
const lexical = (ctx,id) => new Script(id).runInContext(ctx,{timeout:1000});

// Replay in a second realm. Entries must keep the original property bags.
// Each change receives the preceding result, while helper arguments may
// read the original date. Preserve the unmodified realm for a final check.
export function observeChain(row,script,original,ctx) {
  const {path} = row;
  const [,family,calendar] = path.match(pattern);
  const zoned = family === "ZonedDateTime";
  const fields = family === "PlainYearMonth" ? ["month","year"] : ["day","month","year"];
  const owner = ctx.Temporal[family], proto = owner.prototype;
  const kind = zoned ? "PlainDateTime" : family;
  const helpers = lexical(ctx,"TemporalHelpers");
  const expected = lexical(original,"cases");
  const keys = Object.keys(expected);
  assert.deepEqual(keys,keys.length === 1 ? ["year2000"] : ["year2000","year1"],path);
  const entries = [], visited = [], dates = new Map(), edits = new Set();
  let current, table;
  const save = value => {
    assert.equal(Object.getPrototypeOf(value),proto,path);
    assert.ok(!dates.has(value),path);
    verifyDate(value,family,calendar,path);
    dates.set(value,String(value));
    return value;
  };
  ctx.Object.entries = new Proxy(ctx.Object.entries,{
    apply(fn,self,args) {
      assert.equal(self,ctx.Object,path);
      assert.equal(args.length,1,path);
      assert.equal(table,undefined,path);
      table=args[0];
      const list=Reflect.apply(fn,self,args);
      assert.deepEqual(Object.keys(table),keys,path);
      assert.equal(list.length,keys.length,path);
      for (const [index,pair] of list.entries()) {
        const key=keys[index];
        assert.equal(pair.length,2,path);
        assert.equal(pair[0],key,path);
        assert.equal(pair[1],table[key],path);
        assert.deepEqual({...pair[1]},{...expected[key]},path);
        entries.push(pair);
      }
      return list;
    }
  });
  owner.from = new Proxy(owner.from,{
    apply(fn,self,args) {
      assert.equal(self,owner,path);
      assert.equal(args.length,1,path);
      if (current) assert.equal(current.index,fields.length,path);
      const [name,bag] = entries[visited.length];
      assert.equal(ctx.name,name,path);
      assert.equal(ctx.result,bag,path);
      assert.equal(args[0],bag,path);
      assert.equal(bag.calendar,calendar,path);
      const first = save(Reflect.apply(fn,self,args));
      current = {first,last:first,index:0,steps:[]};
      visited.push(current);
      return first;
    }
  });
  proto.with = new Proxy(proto.with,{
    apply(fn,self,args) {
      assert.ok(current && current.index < fields.length,path);
      assert.equal(self,current.last,path);
      assert.equal(current.steps.length,current.index,path);
      assert.equal(args.length,1,path);
      const field = fields[current.index];
      assert.equal(Object.getPrototypeOf(args[0]),ctx.Object.prototype,path);
      assert.deepEqual(Object.keys(args[0]),[field],path);
      assert.ok(!edits.has(args[0]),path);
      edits.add(args[0]);
      const next = save(Reflect.apply(fn,self,args));
      assert.equal(next[field],args[0][field],path);
      current.steps.push({field,next});
      current.last=next;
      return next;
    }
  });
  if (zoned) proto.toPlainDateTime = new Proxy(proto.toPlainDateTime,{
    apply(fn,self,args) {
      assert.equal(self,current.last,path);
      assert.equal(args.length,0,path);
      const step = current.steps[current.index];
      assert.equal(step.plain,undefined,path);
      step.plain = Reflect.apply(fn,self,args);
      verifyDate(step.plain,kind,calendar,path);
      return step.plain;
    }
  });
  const method = "assert"+kind;
  helpers[method] = new Proxy(helpers[method],{
    apply(fn,self,args) {
      const step = current.steps[current.index++];
      assert.equal(args[0],zoned ? step.plain : step.next,path);
      assert.equal(Object.getPrototypeOf(args[0]),ctx.Temporal[kind].prototype,path);
      const label = "afterWith"+step.field[0].toUpperCase()+step.field.slice(1);
      assert.equal(ctx[label],step.next,path);
      if (step.field !== "year") assert.equal(args[1],current.first.year,path);
      if (step.field === "day") {
        assert.equal(args[2],current.first.month,path);
        assert.equal(args[3],current.first.monthCode,path);
      }
      return Reflect.apply(fn,self,args);
    }
  });
  script.runInContext(ctx,{timeout:1500});
  assert.equal(lexical(ctx,"cases"),table,path);
  assert.equal(lexical(ctx,"calendar"),calendar,path);
  assert.equal(visited.length,keys.length,path);
  assert.equal(edits.size,keys.length*fields.length,path);
  for (const row of visited) assert.equal(row.index,fields.length,path);
  for (const [date,text] of dates) assert.equal(String(date),text,path);
  for (const [name,value] of entries) assert.deepEqual({...value},{...expected[name]},path);
  for (const step of current.steps) {
    const label = "afterWith"+step.field[0].toUpperCase()+step.field.slice(1);
    assert.equal(String(original[label]),String(step.next),path);
  }
  for (const realm of [ctx,original]) assert.equal(lexical(realm,"typeof inCal"),"undefined",path);
}
