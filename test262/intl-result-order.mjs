// Use one initialized realm for the original and a second for observation.
// Preflight checks field availability only. It never tests field order.
import assert from "node:assert/strict";
import { Script } from "node:vm";

const digits = {minimumSignificantDigits:1, maximumSignificantDigits:2};
const clock = {
  hourCycle:"h24", weekday:"short", era:"short", year:"numeric", month:"numeric",
  day:"numeric", hour:"numeric", minute:"numeric", second:"numeric", timeZoneName:"short",
};
const forms = {
  ListFormat: [],
  RelativeTimeFormat: [],
  Segmenter: [[],{granularity:"word"}],
  Collator: [[],{numeric:true,caseFirst:"upper"}],
  NumberFormat: [[],{style:"currency",currency:"EUR",currencyDisplay:"symbol",...digits}],
  PluralRules: [[],digits],
  DateTimeFormat: [[],clock],
};
const order = {
  Collator:["locale","usage","sensitivity","ignorePunctuation","collation","numeric","caseFirst"],
  ListFormat:["locale","type","style"],
  RelativeTimeFormat:["locale","style","numeric","numberingSystem"],
  Segmenter:["locale","granularity"],
  NumberFormat:["locale","numberingSystem","style","currency","currencyDisplay","currencySign",
    "minimumIntegerDigits","minimumSignificantDigits","maximumSignificantDigits","useGrouping",
    "notation","signDisplay","roundingIncrement","roundingMode","roundingPriority","trailingZeroDisplay"],
  PluralRules:["locale","type","notation","minimumIntegerDigits","minimumSignificantDigits",
    "maximumSignificantDigits","pluralCategories","roundingIncrement","roundingMode",
    "roundingPriority","trailingZeroDisplay"],
  DateTimeFormat:["locale","calendar","numberingSystem","timeZone","hourCycle","hour12","weekday",
    "era","year","month","day","dayPeriod","hour","minute","second","fractionalSecondDigits","timeZoneName"],
};

function request(path) {
  const [,name,suffix = ""] = /^test\/intl402\/(\w+)\/prototype\/resolvedOptions\/order(-[\w]+)?\.js$/.exec(path) ?? [];
  assert.ok(Object.hasOwn(forms,name),path);
  if (name !== "DateTimeFormat") assert.equal(suffix,"",path);
  if (suffix === "-dayPeriod") {
    return {name,args:[[],{dayPeriod:"short",hour:"numeric",minute:"numeric"}],
      needs:["dayPeriod","hour","minute"]};
  }
  if (suffix === "-fractionalSecondDigits") {
    return {name,args:[[],{fractionalSecondDigits:3,minute:"numeric",second:"numeric"}],
      needs:["fractionalSecondDigits","minute","second"]};
  }
  if (suffix === "-style") return {name,args:forms[name],needs:["hour"]};
  assert.equal(suffix,"",path);
  const needs = name === "Collator" ? ["numeric","caseFirst"] :
    name === "DateTimeFormat" ? Object.keys(clock).slice(1) :
    name === "PluralRules" ? ["notation"] : [];
  return {name,args:forms[name],needs};
}

export function preflightIntlResultOrder(ctx,path) {
  const {name,args,needs} = request(path);
  if (!needs.length) return;
  const value = new ctx.Intl[name](...args).resolvedOptions();
  for (const key of needs) {
    assert.ok(Object.hasOwn(value,key),path + " requires native availability of " + key);
  }
}

export function traceIntlResultOrder(ctx,script,path) {
  preflightIntlResultOrder(ctx,path);
  const {name,args:sample,needs} = request(path);
  const save = [], events = [], probes = [];
  const ctor = ctx.Intl[name], base = ctor.prototype;
  let receiver, options, actual, history, observed;
  const hook = (target,key,handler) => {
    const desc = Object.getOwnPropertyDescriptor(target,key);
    assert.ok(desc?.configurable,path);
    const changed = new Proxy(desc.value,handler);
    Object.defineProperty(target,key,{...desc,value:changed});
    save.push(() => Object.defineProperty(target,key,desc));
    return changed;
  };
  try {
    const selected = hook(ctx.Intl,name,{
      construct(fn,args,newTarget) {
        events.push("new");
        assert.equal(newTarget,selected,path);
        assert.equal(args.length,sample.length,path);
        if (args.length) {
          assert.equal(Object.getPrototypeOf(args[0]),ctx.Array.prototype,path);
          assert.deepEqual(Reflect.ownKeys(args[0]),["length"],path);
          assert.equal(args[0].length,0,path);
          assert.equal(Object.getPrototypeOf(args[1]),ctx.Object.prototype,path);
          assert.deepEqual(Reflect.ownKeys(args[1]),Object.keys(sample[1]),path);
          for (const [k,v] of Object.entries(sample[1])) {
            assert.deepEqual(Object.getOwnPropertyDescriptor(args[1],k),
              {value:v,writable:true,configurable:true,enumerable:true},path);
          }
        }
        receiver = Reflect.construct(fn,args,newTarget);
        assert.equal(Object.getPrototypeOf(receiver),base,path);
        return receiver;
      },
    });
    hook(base,"resolvedOptions",{
      apply(fn,self,args) {
        events.push("resolve");
        assert.equal(self,receiver,path);
        assert.equal(args.length,0,path);
        options = Reflect.apply(fn,self,args);
        assert.equal(Object.getPrototypeOf(options),ctx.Object.prototype,path);
        assert.ok(Object.isExtensible(options),path);
        history = Reflect.ownKeys(options);
        for (const key of history) {
          const d = Object.getOwnPropertyDescriptor(options,key);
          assert.ok(d.writable && d.configurable && d.enumerable && d.value !== undefined,path);
        }
        for (const key of needs) assert.ok(Object.hasOwn(options,key),path);
        if (name === "DateTimeFormat") {
          const has = Object.hasOwn(options,"hour");
          assert.equal(Object.hasOwn(options,"hourCycle"),has,path);
          assert.equal(Object.hasOwn(options,"hour12"),has,path);
          const required = order[name].slice(0,4);
          for (const key of required) assert.ok(Object.hasOwn(options,key),path);
          assert.deepEqual(history,order[name].filter(k => Object.hasOwn(options,k)),path);
        } else {
          assert.deepEqual(history,order[name],path);
        }
        return options;
      },
    });
    hook(ctx.Object,"getOwnPropertyNames",{
      apply(fn,self,args) {
        events.push("names");
        assert.equal(self,ctx.Object,path);
        assert.equal(args.length,1,path);
        assert.equal(args[0],options,path);
        actual = Reflect.apply(fn,self,args);
        assert.equal(Object.getPrototypeOf(actual),ctx.Array.prototype,path);
        assert.deepEqual(Array.from(actual),history,path);
        return actual;
      },
    });
    hook(ctx.Array.prototype,"indexOf",{
      apply(fn,self,args) {
        const result = Reflect.apply(fn,self,args);
        if (actual !== undefined && self === actual) {
          assert.equal(args.length,1,path);
          probes.push([args[0],result]);
        }
        return result;
      },
    });
    assert.equal(script.runInContext(ctx,{timeout:1500}),undefined,path);
    observed = new Script("({options, expected, actual, i})").runInContext(ctx,{timeout:500});
  } finally {
    for (const restore of save.reverse()) restore();
  }
  assert.deepEqual(events,["new","resolve","names"],path);
  assert.equal(observed.options,options,path);
  assert.equal(observed.actual,actual,path);
  const expected = Array.from(observed.expected);
  assert.equal(observed.i,expected.length,path);
  assert.equal(expected[0],"locale",path);
  assert.deepEqual(Array.from(actual),history,path);
  const log = [["locale",history.indexOf("locale")]];
  assert.ok(log[0][1] >= 0,path);
  for (let i=1; i<expected.length; ++i) {
    const a = expected[i-1], b = expected[i];
    const earlier = history.indexOf(a), later = history.indexOf(b);
    assert.ok(0 <= earlier && earlier < later,path);
    log.push([a,earlier],[b,later]);
  }
  assert.deepEqual(probes,log,path);
}
