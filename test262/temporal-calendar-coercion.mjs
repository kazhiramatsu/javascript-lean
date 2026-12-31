import assert from "node:assert/strict";
import { Script } from "node:vm";
import { observeStringOption } from "./temporal-string-option.mjs";

const route = /^test\/intl402\/Temporal\/(PlainDate|PlainDateTime|PlainMonthDay|PlainYearMonth|ZonedDateTime)\/prototype\/(toString)\/(calendarname)-wrong-type\.js$/;
const positions = {PlainDate:3,PlainDateTime:9,PlainMonthDay:2,PlainYearMonth:2,ZonedDateTime:2};
const ctorRealm = new Script("Temporal");

export function calendarCoercionSite(path) {
  const hit = route.exec(path);
  if (hit) return {family:hit[1],profile:"temporalCalendarCoercion",features:["Temporal"]};
}

// Use a second realm to check the constructor argument, receiver and
// conversion trace without changing the ordinary execution.
export function observeCalendarCoercion(row,script,ctx) {
  const {path} = row, {family} = calendarCoercionSite(path);
  const T = ctorRealm.runInContext(ctx,{timeout:1000}), original = T[family];
  let instance, results = 0;
  const wrapped = new Proxy(original,{construct(fn,args,target) {
    assert.equal(target,wrapped,path);
    assert.equal(instance,undefined,path);
    assert.equal(args.length,positions[family]+1,path);
    assert.equal(args.at(-1),"gregory",path);
    instance = Reflect.construct(fn,args,target);
    assert.equal(instance.calendarId,"gregory",path);
    return instance;
  }});
  T[family] = wrapped;
  observeStringOption(row,script,ctx,route,(receiver,value) => {
    assert.equal(receiver,instance,path);
    assert.ok(value.endsWith("[u-ca=gregory]"),path);
    results++;
  });
  assert.ok(instance && results === 1,path);
}
