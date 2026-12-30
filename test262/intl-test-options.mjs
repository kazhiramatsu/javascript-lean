import assert from "node:assert/strict";

const files = new Map([
  ["test/intl402/Collator/test-option-ignorePunctuation.js","8a1213289623010edd730ab235ebf6d1fbf7813df55a0faac42fab762b68c9f6"],
  ["test/intl402/Collator/test-option-numeric-and-caseFirst.js","6bfc482420291103f27d039e1fbfc6975bc6cf4197410aa6ba680c8a6f2d6bd6"],
  ["test/intl402/DateTimeFormat/test-option-hour12.js","fa32cf9557b03fff9a65082c298aa1a86aed36e22361ff1bdb10b96bd95fa895"],
  ["test/intl402/DateTimeFormat/test-option-date-time-components.js","769eff8de24c724987468338711800a876f3f627547aaecbf5a6bf9b7023d1fd"]
]);

export const intlTestOptionsSite = path => files.has(path);
export function intlTestOptionsMetadata(row,profile) {
  const {path} = row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,"intlTestOptions",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],["testIntl.js"],["assert.js","sta.js","testIntl.js"],
      ["sloppy","strict"]],path);
}

const names = ["narrow","short","long"], digits = ["2-digit","numeric"];
const components = {
  weekday:names,era:names,year:digits,month:[...digits,...names],day:digits,hour:digits,
  minute:digits,second:digits,timeZoneName:["short","long"],
};
const paired = {hour:"numeric",minute:"numeric"};
const cases = ["upper","lower","false"];
function plan(path) {
  switch (path.split("/").at(-1)) {
    case "test-option-ignorePunctuation.js":
      return [["ignorePunctuation",undefined,false]];
    case "test-option-numeric-and-caseFirst.js":
      return [["numeric",undefined,undefined,{isOptional:true}],
        ["caseFirst",cases,undefined,{isOptional:true}]];
    case "test-option-hour12.js":
      return [["hour12",undefined,undefined,{extra:{any:paired}}],
        ["hour12",undefined,undefined,{noReturn:true}]];
    case "test-option-date-time-components.js":
      return Object.entries(components).map(([name,values]) => [name,values,undefined,{isILD:true}]);
    default: assert.fail(path);
  }
}

function own(out,key,path) {
  const desc = Object.getOwnPropertyDescriptor(out,key);
  if (!desc) {
    assert.equal(key in out,false,path);
    return undefined;
  }
  assert.deepEqual(desc,{value:desc.value,configurable:true,writable:true,enumerable:true},path);
  assert.notEqual(desc.value,undefined,path);
  return desc.value;
}

function clock(out,show,requested,path) {
  const actual = own(out,"hour12",path);
  if (show) {
    assert.ok(digits.includes(own(out,"hour",path)),path);
    const hc = own(out,"hourCycle",path);
    assert.ok(["h11","h12","h23","h24"].includes(hc),path);
    assert.equal(actual,hc === "h11" || hc === "h12",path);
    if (requested !== undefined) assert.equal(actual,requested,path);
  } else {
    for (const name of ["hour","hourCycle","hour12"]) assert.equal(own(out,name,path),undefined,path);
  }
}

// Check only locale-data and optional-key conditions in a separate
// calibration step, before putting any hooks on the helper.
export function preflightIntlTestOptions(ctx,path) {
  assert.ok(files.has(path),path);
  const C = ctx.Intl[path.split("/")[2]];
  const resolve = props => new C(undefined,props).resolvedOptions();
  for (const [k,values,,flags] of plan(path)) {
    if (k === "ignorePunctuation") {
      assert.equal(own(resolve({}),k,path),false,path);
    } else if (flags?.isOptional) {
      const available = values ?? [true,false];
      const fallback = own(resolve({}),k,path);
      assert.ok(fallback === undefined || available.includes(fallback),path);
      for (const x of available)
        assert.equal(own(resolve({[k]:x}),k,path),fallback === undefined ? undefined : x,path);
    } else if (k === "hour12") {
      const pairedTime = !flags.noReturn;
      for (const requested of pairedTime ? [true,false,undefined] : [true,false]) {
        const test = requested === undefined ? {} : {hour12:requested};
        clock(resolve({...test,...flags.extra?.any}),pairedTime,requested,path);
      }
    } else if (k === "timeZoneName") {
      for (const requested of [...values,undefined]) {
        const out = resolve(requested === undefined ? {} : {timeZoneName:requested});
        const actual = own(out,k,path);
        assert.ok(actual === undefined || values.includes(actual),path);
      }
    }
  }
}

const object = Symbol("method"), absent = Symbol("fallback");
function schedule([key,values,,flags]) {
  const rows = [];
  const add = (input,invalid=false) => {
    const props = input === absent ? {} : {[key]:input};
    const converted = input === absent ? undefined : input === object ? values[0] :
      values ? input : Boolean(input);
    rows.push({input,props:{...props,...flags?.extra?.any},converted,invalid});
  };
  if (values) {
    for (const x of [...values,object]) add(x);
    for (const x of ["invalidValue",-1,null,values[0].toUpperCase()]) add(x,true);
  } else {
    for (const x of [true,false,888,0]) add(x);
  }
  if (!flags?.noReturn) add(absent);
  return rows;
}

function traceInvocation(ctx,path,helper,self,args,Ctor,current,seen) {
  const [key,values,fallback,spec] = current;
  assert.equal(args.length,spec ? 6 : 5,path);
  assert.equal(args[0],Ctor,path);
  assert.equal(args[1],key,path);
  assert.equal(args[2],values ? "string" : "boolean",path);
  if (values) {
    assert.equal(Object.getPrototypeOf(args[3]),ctx.Array.prototype,path);
    assert.deepEqual(Array.from(args[3]),values,path);
  } else assert.equal(args[3],undefined,path);
  assert.equal(args[4],fallback,path);
  if (spec) assert.deepEqual(JSON.parse(JSON.stringify(args[5])),spec,path);
  const rows = schedule(current), allowed = values ?? [true,false];
  let cursor = 0, receiver, phase = "idle", marker, toString, optional;
  const conversions = [];
  const fresh = (x,proto) => {
    assert.equal(Object.getPrototypeOf(x),proto,path);
    assert.ok(!seen.has(x),path);
    seen.add(x);
  };

  const wrapped = new Proxy(Ctor,{
    apply() { assert.fail(path); },
    construct(fn,argv,target) {
      const row = rows[cursor];
      assert.equal(phase,"idle",path);
      assert.equal(target,wrapped,path);
      assert.equal(argv.length,2,path);
      assert.equal(argv[0],undefined,path);
      const options = argv[1];
      fresh(options,ctx.Object.prototype);
      assert.deepEqual(Reflect.ownKeys(options),Object.keys(row.props),path);
      for (const [name,value] of Object.entries(row.props)) {
        if (value !== object) assert.equal(options[name],value,path);
        else {
          marker = options[name];
          fresh(marker,ctx.Object.prototype);
          assert.deepEqual(Reflect.ownKeys(marker),["toString"],path);
          toString = Object.getOwnPropertyDescriptor(marker,"toString");
          Object.defineProperty(marker,"toString",{...toString,value:new Proxy(toString.value,{
            apply(original,that,callArgs) {
              assert.equal(that,marker,path);
              assert.equal(callArgs.length,0,path);
              assert.equal(cursor,phase === "construct" ? values.length : values.length+1,path);
              conversions.push(phase);
              const v = Reflect.apply(original,that,callArgs);
              assert.equal(v,values[0],path);
              return v;
            }
          })});
        }
      }
      const expectedReads = [key,...Object.keys(spec?.extra?.any ?? {})], reads = [];
      const bag = new Proxy(options,{get(o,k,r) {
        assert.equal(phase,"construct",path);
        if (expectedReads.includes(k)) reads.push(k);
        return Reflect.get(o,k,r);
      }});
      phase = "construct";
      try {
        receiver = Reflect.construct(fn,[undefined,bag],target);
      } catch (err) {
        assert.equal(row.invalid,true,path);
        assert.deepEqual(reads,expectedReads,path);
        fresh(err,ctx.RangeError.prototype);
        assert.equal(err.name,"RangeError",path);
        cursor++;
        phase = "idle";
        throw err;
      }
      assert.deepEqual(reads,expectedReads,path);
      assert.equal(row.invalid,false,path);
      fresh(receiver,Ctor.prototype);
      phase = "resolve";
      return receiver;
    }
  });
  const proto = Ctor.prototype;
  const resolve = Object.getOwnPropertyDescriptor(proto,"resolvedOptions");
  Object.defineProperty(proto,"resolvedOptions",{...resolve,value:new Proxy(resolve.value,{
    apply(fn,instance,argv) {
      assert.equal(phase,"resolve",path);
      assert.equal(instance,receiver,path);
      assert.equal(argv.length,0,path);
      const out = Reflect.apply(fn,instance,argv), row = rows[cursor];
      fresh(out,ctx.Object.prototype);
      const actual = own(out,key,path);
      if (key === "hour12") clock(out,!spec.noReturn,row.converted,path);
      phase = "read";
      if (spec?.noReturn) {
        assert.equal(actual,undefined,path);
        return new Proxy(out,{getOwnPropertyDescriptor(o,k) {
          assert.equal(phase,"read",path);
          assert.equal(k,key,path);
          const d = Object.getOwnPropertyDescriptor(o,k);
          assert.equal(d,undefined,path);
          phase = "idle";
          cursor++;
          return d;
        }});
      }
      if (spec?.isOptional) {
        optional ??= actual !== undefined;
        assert.equal(actual !== undefined,optional,path);
      }
      if (spec?.isILD) assert.ok(actual === undefined || values.includes(actual),path);
      else if (optional !== false) {
        if (row.input !== absent) assert.equal(actual,row.converted,path);
        else if (fallback !== undefined) assert.equal(actual,fallback,path);
        else assert.ok(allowed.includes(actual),path);
      }
      return new Proxy(out,{get(o,k,r) {
        assert.equal(phase,"read",path);
        assert.equal(k,key,path);
        const value = Reflect.get(o,k,r);
        assert.equal(value,actual,path);
        phase = "idle";
        cursor++;
        return value;
      }});
    }
  })});
  try {
    args[0] = wrapped;
    assert.equal(Reflect.apply(helper,self,args),undefined,path);
    assert.equal(phase,"idle",path);
    assert.equal(cursor,rows.length,path);
    assert.deepEqual(conversions,!values ? [] : spec?.isILD ? ["construct"] : ["construct","idle"],path);
    return cursor;
  } finally {
    if (toString) Object.defineProperty(marker,"toString",toString);
    Object.defineProperty(proto,"resolvedOptions",resolve);
  }
}

export function traceIntlTestOptions(ctx,script,path) {
  preflightIntlTestOptions(ctx,path);
  const invocations = plan(path), seen = new Set();
  const Ctor = ctx.Intl[path.split("/")[2]];
  const original = Object.getOwnPropertyDescriptor(ctx,"testOption");
  let index = 0, count = 0;
  Object.defineProperty(ctx,"testOption",{...original,value:new Proxy(original.value,{
    apply(fn,self,args) {
      count += traceInvocation(ctx,path,fn,self,args,Ctor,invocations[index++],seen);
      return undefined;
    }
  })});
  try {
    assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
    assert.equal(index,invocations.length,path);
    assert.equal(count,invocations.reduce((n,r) => n + schedule(r).length,0),path);
    return count;
  } finally {
    Object.defineProperty(ctx,"testOption",original);
  }
}
