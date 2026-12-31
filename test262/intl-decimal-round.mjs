// The helper uses four BMP alphabets, two Number calibration calls and
// string property keys, with optional explicit Number conversion. Check local data independently,
// then observe the actual testIntl.js call graph in a second realm.
import assert from "node:assert/strict";

const prefix = "test/intl402/NumberFormat/prototype/format/format-";
const tables = {
  arab: "٠١٢٣٤٥٦٧٨٩",
  latn: "0123456789",
  thai: "๐๑๒๓๔๕๖๗๘๙",
  hanidec: "〇一二三四五六七八九",
};
const modes = ["ceil","expand","floor","half-ceil","half-even","half-expand",
  "half-floor","half-trunc","trunc"];
const priorities = ["auto","less-precision","more-precision"];
const steps = [1,2,5,10,20,25,50,100,200,250,500,1000,2000,2500,5000];

export function decimalRoundSite(path) {
  if (!path.startsWith(prefix) || !path.endsWith(".js")) return;
  const label = path.slice(prefix.length,-3);
  if (steps.some(n => label === "rounding-increment-" + n)) return {calls:2,rows:5,v3:true};
  if (modes.some(m => label === "rounding-mode-" + m)) return {calls:1,rows:10,v3:true};
  if (priorities.some(p => label === "rounding-priority-" + p)) return {calls:4,rows:1,v3:true};
  if (["fraction-digits-precision","significant-digits-precision"].includes(label)) {
    return {calls:1,rows:2,v3:false};
  }
  if (label === "significant-digits") return {calls:1,v3:false};
}

function expect(path) {
  const site = decimalRoundSite(path);
  assert.ok(site,path);
  return site;
}

export function decimalRoundMetadata(row,profile) {
  const {path} = row;
  assert.equal(profile,"intlDecimalRound",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],expect(path).v3 ? ["Intl.NumberFormat-v3"] : [],
      ["testIntl.js"],["assert.js","sta.js","testIntl.js"]],path);
}

function count() {
  return Object.fromEntries(Object.keys(tables).map(k => [k,{run:0,skip:0,rows:0}]));
}

function digitText(text,digits) {
  return text.replace(/[0-9]/g,d => digits[Number(d)]);
}

// Do not assume ASCII signs, spaces, decimal separators, or a particular
// bidirectional mark. Require one ungrouped integer span and an optional
// non-empty decimal separator followed by a nonempty fraction.
function fields(formatter, x, digits, path) {
  const parts = Array.from(formatter.formatToParts(x),({type,value}) => ({type,value}));
  const integer = parts.findIndex(p => p.type === "integer");
  assert.ok(integer >= 0,path);
  let end = integer+1;
  let separator, fraction;
  if (parts[end]?.type === "decimal") {
    separator = parts[end++].value;
    assert.ok(separator.length > 0,path);
    assert.equal(parts[end]?.type,"fraction",path);
    fraction = parts[end++].value;
  }
  const side = list => {
    assert.ok(list.every(p => ["literal","minusSign"].includes(p.type)),path);
    return list.map(p => p.value).join("");
  };
  const left = side(parts.slice(0,integer));
  const right = side(parts.slice(end));
  for (const c of left + (separator ?? "") + right) assert.ok(!digits.includes(c),path);
  for (const s of [parts[integer].value,fraction]) {
    if (s === undefined) continue;
    assert.ok(s.length > 0 && Array.from(s).every(c => digits.includes(c)),path);
  }
  return {left,right,separator,integer:parts[integer].value,fraction,
    full:parts.map(p => p.value).join("")};
}

export function preflightIntlDecimalRound(ctx,path) {
  return preflightIntlRoundGroups(ctx,path,expect(path));
}

export function preflightIntlRoundGroups(ctx,path,profile) {
  const alphabet=profile.order??Object.keys(tables);
  assert.deepEqual([...alphabet].sort(),Object.keys(tables).sort(),path);
  const ctor = ctx.Intl.NumberFormat;
  const locales = [new ctor().resolvedOptions().locale,"ar","de","th","ja"];
  const counts = count(), grid = [];
  for (const locale of locales) {
    assert.equal(ctx.getLocaleBaseName(locale),locale,path);
    for (const name of alphabet) {
      const digits=tables[name];
      assert.equal(ctx.numberingSystemDigits[name],digits,path);
      const requested = locale + "-u-nu-" + name;
      const formatter = new ctor(requested,{useGrouping:false,minimumFractionDigits:1,
        maximumFractionDigits:1});
      const {numberingSystem} = formatter.resolvedOptions();
      const enabled = name === numberingSystem;
      const parts = [];
      if (enabled) {
        counts[name].run++;
        for (const sign of [1,-1]) {
          const marker = sign * 9876543210.5;
          const report = fields(formatter,marker,digits,path);
          assert.equal(report.integer,digitText("9876543210",digits),path);
          assert.equal(report.fraction,digits[5],path);
          assert.equal(report.full,formatter.format(marker),path);
          const {left,right,separator} = report;
          parts.push({left,right,separator});
        }
      } else counts[name].skip++;
      grid.push({requested,name,numberingSystem,enabled,parts});
    }
  }
  for (const counter of Object.values(counts)) {
    assert.equal(counter.run+counter.skip,locales.length,path);
    assert.ok(counter.run > 0,path);
  }
  return {locales,grid,counts};
}

function rendered(report,sample,actual,path) {
  assert.equal(report.left,sample.left,path);
  assert.equal(report.right,sample.right,path);
  if (report.separator !== undefined) assert.equal(report.separator,sample.separator,path);
  assert.equal(report.full,actual,path);
}

function expected(raw,digits,sample) {
  const [whole,fraction] = raw.replace(/^-/,"").split(".");
  return sample.left + digitText(whole,digits) +
    (fraction === undefined ? "" : sample.separator + digitText(fraction,digits)) + sample.right;
}

export function traceIntlDecimalRound(ctx,script,path) {
  return traceIntlRoundGroups(ctx,script,path,expect(path));
}

export function traceIntlRoundGroups(ctx,script,path,profile) {
  const preflight = preflightIntlRoundGroups(ctx,path,profile);
  const calls = [];
  const source = Object.getOwnPropertyDescriptor(ctx.Intl,"NumberFormat");
  const ctor = source.value, proto = ctor.prototype;
  const resolver = Object.getOwnPropertyDescriptor(proto,"resolvedOptions");
  const format = Object.getOwnPropertyDescriptor(proto,"format");
  const helper = ctx.testNumberFormat;
  assert.equal(typeof helper,"function",path);
  let first, current, meter;

  function finish() {
    if (!current) return;
    assert.ok(current.done,path);
    const count = current.slot?.enabled ? current.input.length : 0;
    assert.equal(current.seen,count,path);
    assert.equal(current.got,count,path);
  }
  const service = new Proxy(ctor,{
    apply() { assert.fail(path); },
    construct(fn,args,target) {
      assert.equal(target,service,path);
      finish();
      const initial = !first;
      let slot, input = [];
      if (initial) {
        assert.equal(meter,undefined,path);
        assert.equal(args.length,0,path);
      } else {
        assert.ok(meter && meter.index < preflight.grid.length,path);
        slot = preflight.grid[meter.index++];
        assert.equal(args.length,2,path);
        assert.equal(args[0],slot.requested,path);
        assert.equal(args[1],meter.bag,path);
        input = [1.1,-1.1,...meter.values];
      }
      const owner = Reflect.construct(fn,args);
      assert.equal(Object.getPrototypeOf(owner),proto,path);
      current = {slot,owner,input,seen:0,got:0,done:false};
      if (initial) first = current;
      return owner;
    },
  });
  const read = new Proxy(resolver.value,{
    apply(fn,self,args) {
      assert.equal(current.owner,self,path);
      assert.equal(current.done,false,path);
      assert.equal(args.length,0,path);
      const out = Reflect.apply(fn,self,args);
      if (current === first) assert.equal(out.locale,preflight.locales[0],path);
      else {
        const slot = current.slot;
        assert.equal(out.numberingSystem,slot.numberingSystem,path);
        const stat = meter.stats[slot.name];
        if (slot.enabled) stat.run++;
        else stat.skip++;
      }
      current.done = true;
      return out;
    },
  });
  const get = new Proxy(format.get,{
    apply(fn,self,args) {
      const ref = current;
      assert.equal(ref.owner,self,path);
      assert.equal(ref.done,true,path);
      assert.equal(ref.slot.enabled,true,path);
      assert.equal(args.length,0,path);
      const index = ref.got++;
      assert.equal(index,ref.seen,path);
      const bound = Reflect.apply(fn,self,args);
      return new Proxy(bound,{
        apply(method,receiver,params) {
          assert.equal(current,ref,path);
          assert.equal(receiver,ref.owner,path);
          assert.equal(index,ref.seen++,path);
          assert.ok(index < ref.input.length,path);
          assert.equal(params.length,1,path);
          const x = params[0];
          assert.equal(x,ref.input[index],path);
          if(index>=2 && meter.numeric) {
            assert.equal(ref.converted,index,path);
            ref.converted=undefined;
          }
          const actual = Reflect.apply(method,receiver,params);
          const {name,parts} = ref.slot;
          const digits = tables[name];
          const inspected = fields(ref.owner,x,digits,path);
          if (index < 2) {
            assert.notEqual(inspected.separator,undefined,path);
            rendered(inspected,parts[index],actual,path);
          } else {
            const raw = meter.rows[meter.keys[index-2]];
            assert.equal(typeof raw,"string",path);
            const sample = parts[raw.startsWith("-") ? 1 : 0];
            rendered(inspected,sample,actual,path);
            assert.equal(actual,expected(raw,digits,sample),path);
            meter.stats[name].rows++;
          }
          return actual;
        },
      });
    },
  });
  const replay = new Proxy(helper,{
    apply(fn,self,args) {
      assert.ok(first?.done && meter === undefined,path);
      const group=profile.groups?.[calls.length];
      const numeric=group?.number===true;
      assert.equal(args.length,numeric?5:4,path);
      const [locales,order,bag,rows,custom] = args;
      assert.deepEqual(Array.from(locales),preflight.locales,path);
      assert.deepEqual(Array.from(order),profile.order??Object.keys(tables),path);
      assert.equal(Object.getPrototypeOf(bag),ctx.Object.prototype,path);
      assert.equal(Object.getPrototypeOf(rows),ctx.Object.prototype,path);
      const keys = Object.getOwnPropertyNames(rows);
      assert.ok(keys.length > 0,path);
      if (profile.rows !== undefined) assert.equal(keys.length,profile.rows,path);
      if(group) {
        assert.equal(keys.length,group.size,path);
        if(group.field!==undefined) assert.deepEqual(keys,[group.field],path);
      }
      if(profile.options) profile.options(calls.length,bag,rows,ctx,path);
      const stats = count();
      const values=numeric?keys.map(x=>Number(x)):keys;
      meter = {bag,rows,keys,values,numeric,stats,index:0};
      let original;
      if(numeric) {
        assert.equal(Object.getPrototypeOf(custom),ctx.Object.prototype,path);
        assert.deepEqual(Reflect.ownKeys(custom),["makeInput"],path);
        original=Object.getOwnPropertyDescriptor(custom,"makeInput");
        assert.deepEqual(original,{value:ctx.Number,writable:true,enumerable:true,configurable:true},path);
        const observed=new Proxy(original.value,{apply(convert,that,argv) {
          // Evaluation of formatter.format precedes evaluation of makeInput(input).
          const i=current.seen;
          assert.equal(that,undefined,path);
          assert.equal(current.got,i+1,path);
          assert.ok(current.slot.enabled && i>=2 && i<current.input.length,path);
          assert.equal(current.converted,undefined,path);
          assert.deepEqual(Array.from(argv),[keys[i-2]],path);
          const v=Reflect.apply(convert,that,argv);
          assert.equal(v,values[i-2],path);
          current.converted=i;
          return v;
        }});
        Object.defineProperty(custom,"makeInput",{...original,value:observed});
      }
      let result;
      try { result = Reflect.apply(fn,self,args); }
      finally { if(numeric) Object.defineProperty(custom,"makeInput",original); }
      assert.equal(result,undefined,path);
      finish();
      assert.equal(meter.index,20,path);
      for (const [name,stat] of Object.entries(stats)) {
        assert.equal(stat.run,preflight.counts[name].run,path);
        assert.equal(stat.skip,preflight.counts[name].skip,path);
        assert.equal(stat.rows,stat.run*keys.length,path);
      }
      calls.push(stats);
      meter = undefined;
      return result;
    },
  });
  try {
    Object.defineProperty(ctx.Intl,"NumberFormat",{...source,value:service});
    Object.defineProperty(proto,"resolvedOptions",{...resolver,value:read});
    Object.defineProperty(proto,"format",{...format,get});
    ctx.testNumberFormat = replay;
    assert.equal(script.runInContext(ctx,{timeout:4500}),undefined,path);
    finish();
    assert.equal(calls.length,profile.calls,path);
    return {preflight,calls};
  } finally {
    ctx.testNumberFormat = helper;
    Object.defineProperty(proto,"format",format);
    Object.defineProperty(proto,"resolvedOptions",resolver);
    Object.defineProperty(ctx.Intl,"NumberFormat",source);
  }
}
