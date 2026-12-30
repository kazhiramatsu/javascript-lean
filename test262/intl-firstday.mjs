import assert from "node:assert/strict";

const plans = {
  "constructor-options-firstDayOfWeek-valid.js": ["toString",true,57],
  "prototype/firstDayOfWeek/valid-id.js": ["firstDayOfWeek",false,16],
  "prototype/firstDayOfWeek/valid-options.js": ["firstDayOfWeek",true,44],
  "prototype/getWeekInfo/firstDay-by-id.js": ["getWeekInfo",false,7],
  "prototype/getWeekInfo/firstDay-by-option.js": ["getWeekInfo",true,23],
};

function plan(path) {
  const key = path.replace(/^test\/intl402\/Locale\//,"");
  assert.ok(path !== key && Object.hasOwn(plans,key),path);
  const [method,option,count] = plans[key];
  const week = method === "getWeekInfo";
  return {method,option,count,week,slots:(option?2:1)+(week?0:1)};
}

export function firstDayMetadata(row,profile) {
  const p = plan(row.path);
  assert.equal(profile,"intlFirstDay",row.path);
  const features = ["Intl.Locale","Intl.Locale-info"];
  if (p.week) features.unshift("Reflect");
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],features,[],["assert.js","sta.js"],["sloppy","strict"]],row.path);
}

const days = ["sun","mon","tue","wed","thu","fri","sat","sun"];
function slot(s) {
  const lower = s.toLowerCase();
  if (lower === "true") return "";
  return /^[0-7]$/.test(s) ? days[Number(s)] : lower;
}

function checkWeek(ctx,answer,expected,path) {
  assert.equal(Object.getPrototypeOf(answer),ctx.Object.prototype,path);
  assert.equal(answer.firstDay,days.lastIndexOf(expected),path);
  assert.equal(Array.isArray(answer.weekend),true,path);
  assert.ok(answer.weekend.length>0,path);
  let prev = 0;
  for (const n of answer.weekend) {
    assert.ok(Number.isInteger(n) && prev < n && n <= 7,path);
    prev = n;
  }
}

// Second realm only. Never infer the option or the observation from
// the values expected in the assertion table.
export function traceIntlFirstDay(ctx,script,path) {
  const p = plan(path);
  const Locale = ctx.Intl.Locale;
  const proto = Locale.prototype;
  const desc = Object.getOwnPropertyDescriptor(proto,p.method);
  const which = p.method === "firstDayOfWeek" ? "get" : "value";
  const nativeSlot = Object.getOwnPropertyDescriptor(proto,"firstDayOfWeek").get;
  let step=0, object, raw, expected;
  const wrapped = new Proxy(Locale,{
    construct(fn,args,target) {
      assert.ok(step < p.count*p.slots,path);
      assert.equal(object,undefined,path);
      assert.equal(target,wrapped,path);
      const phase = step % p.slots;
      assert.equal(args.length,p.option ? 2 : 1,path);
      if (p.option) {
        assert.equal(args[0],phase === 1 ? "en-u-fw-WED" : "en",path);
        assert.equal(Object.getPrototypeOf(args[1]),ctx.Object.prototype,path);
        assert.deepEqual(Reflect.ownKeys(args[1]),["firstDayOfWeek"],path);
        const v = Object.getOwnPropertyDescriptor(args[1],"firstDayOfWeek").value;
        assert.ok(v === null || ["number","bigint","string","boolean"].includes(typeof v),path);
        if (phase === 0) raw = v;
        if (phase === 1) assert.equal(v,raw,path);
        if (phase === 2) assert.equal(v,String(raw).toUpperCase(),path);
        expected = slot(String(v));
      } else {
        assert.match(args[0],/^en-u-fw(?:-[a-z0-9]{3,8})*$/i,path);
        if (phase === 0) raw = args[0];
        if (phase === 1) assert.equal(args[0],raw.toUpperCase(),path);
        expected = slot(args[0].slice(8));
      }
      object = Reflect.construct(fn,args,fn);
      assert.equal(Reflect.apply(nativeSlot,object,[]),expected,path);
      return object;
    }
  });
  ctx.Intl.Locale = wrapped;
  try {
    Object.defineProperty(proto,p.method,{...desc,[which]:new Proxy(desc[which],{
      apply(fn,self,args) {
        assert.ok(object && self === object,path);
        assert.equal(args.length,0,path);
        const answer = Reflect.apply(fn,self,args);
        if (p.week) checkWeek(ctx,answer,expected,path);
        else if (p.method === "toString")
          assert.equal(answer,"en-u-fw"+(expected?"-"+expected:""),path);
        else assert.equal(answer,expected,path);
        object=undefined;
        step++;
        return answer;
      }
    })});
    assert.equal(script.runInContext(ctx,{timeout:1800}),undefined,path);
    assert.equal(step,p.count*p.slots,path);
    assert.equal(object,undefined,path);
    return step;
  } finally {
    Object.defineProperty(proto,p.method,desc);
    ctx.Intl.Locale=Locale;
  }
}
