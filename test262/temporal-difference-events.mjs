import assert from "node:assert/strict";
import { monitorBags, expectedReads } from "./temporal-bag-events.mjs";
import { fieldOrder, fieldHint } from "./temporal-field-events.mjs";

const request = /^test\/built-ins\/Temporal\/(Instant|PlainDate|PlainTime|PlainDateTime|PlainYearMonth|ZonedDateTime)\/prototype\/(since|until)\/order-of-operations\.js$/;
export function differenceEventsSite(path) {
  const hit = request.exec(path);
  if (!hit) return;
  return {family:hit[1],method:hit[2],features:["Temporal"],profile:"temporalDifferenceEvents"};
}

const optionKeys = ["largestUnit","roundingIncrement","roundingMode","smallestUnit"];
const hint = key => key === "roundingIncrement" ? "valueOf" : "toString";

export function observeDifferenceEvents(row,script,ctx) {
  const {path} = row, {family,method} = differenceEventsSite(path);
  const instant = family === "Instant";
  const identical = instant || (family === "PlainTime" && method === "until");
  const monitor = monitorBags(ctx,path,{allowStandalone:instant});
  const {T,A,Type,bags,events,comparisons,standalone} = monitor;
  const proto = T[family].prototype, results = new Set();
  let receiver, failure, caught = false, calls = 0;
  proto[method] = new Proxy(proto[method],{
    apply(fn,self,args) {
      receiver ??= self;
      assert.equal(self,receiver,path);
      assert.equal(Object.getPrototypeOf(self),proto,path);
      assert.equal(comparisons.length,calls,path);
      assert.equal(events.length,0,path);
      assert.equal(monitor.log.length,0,path);
      assert.equal(args.length,2,path);
      const index = calls++;
      const retry = index === 1 + Number(identical);
      const options = bags[instant ? 0 : 1];
      let expected;
      if (instant) {
        assert.equal(standalone.length,calls,path);
        const {wrapper,value,label} = standalone[index];
        assert.equal(args[0],wrapper,path);
        assert.equal(typeof value,"string",path);
        if (retry) {
          assert.equal(value,standalone[0].value,path);
          assert.equal(label,standalone[0].label,path);
          assert.notEqual(wrapper,standalone[0].wrapper,path);
        }
        expected = ["get " + label + ".toString","call " + label + ".toString"];
      } else {
        const other = bags[index && !retry ? 2 : 0];
        assert.equal(args[0],other.proxy,path);
        expected = expectedReads(other,fieldOrder(family,false),fieldHint);
      }
      if (retry) {
        assert.equal(args[1],null,path);
        try {
          return Reflect.apply(fn,self,args);
        } catch (e) {
          assert.equal(Object.getPrototypeOf(e),Type.prototype,path);
          assert.deepEqual(events,expected,path);
          failure = e;
          throw e;
        }
      }
      assert.equal(args[1],options.proxy,path);
      expected.push(...expectedReads(options,optionKeys,hint));
      const output = Reflect.apply(fn,self,args);
      assert.deepEqual(events,expected,path);
      assert.equal(Object.getPrototypeOf(output),T.Duration.prototype,path);
      assert.ok(!results.has(output),path);
      assert.equal(output.blank,index === 1,path);
      results.add(output);
      return output;
    },
  });
  A.throws = new Proxy(A.throws,{
    apply(fn,self,args) {
      assert.ok(!caught && !failure,path);
      assert.equal(args[0],Type,path);
      const out = Reflect.apply(fn,self,args);
      assert.ok(failure,path);
      caught = true;
      return out;
    },
  });
  script.runInContext(ctx,{timeout:1000});
  assert.ok(caught,path);
  assert.equal(bags.length,instant ? 1 : 2 + Number(identical),path);
  assert.equal(calls,2 + Number(identical),path);
  assert.equal(results.size,calls-1,path);
  assert.equal(comparisons.length,calls,path);
  assert.equal(events.length,0,path);
  assert.equal(monitor.log.length,0,path);
}
