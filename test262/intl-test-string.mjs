import assert from "node:assert/strict";

const files = new Map([
  ["test/intl402/Collator/test-option-localeMatcher.js","87923fba4a60fa85136b420e623d6226343a08f73e31305dcfbfa49acda7e1a3"],
  ["test/intl402/Collator/test-option-sensitivity.js","4ecaa623a23c23c0a0e759e02c3a6077bab744cf8be57e7bc82c96318bfc60be"],
  ["test/intl402/Collator/test-option-usage.js","80e7f8ea3f5b4ee7f211006065c51323106718593defcc563e38074818b6b95d"],
  ["test/intl402/DateTimeFormat/test-option-formatMatcher.js","b2cb5e0d2745bd933f262774c8097c49b979fc9a1ca4ba891ad80b5d392a83f5"],
  ["test/intl402/DateTimeFormat/test-option-localeMatcher.js","b144db3cbe5cd95520df96b734ab589a272c518ff558c683f12b3c690fa06f86"],
  ["test/intl402/DurationFormat/constructor-options-localeMatcher-valid.js","e8f3da5856914597b68635c3c128a274db8e61bc41a22b9b0393e70a660046ff"],
  ["test/intl402/NumberFormat/test-option-currencyDisplay.js","f0a8ab3dfcccf080e3da1213f954743474406d18a29cfb2728fd5c2c26065ba4"],
  ["test/intl402/NumberFormat/test-option-localeMatcher.js","3a93b8ef70bca298f57b89d396fade61f0d5493fcea3c4003ea236c423e1fabf"],
  ["test/intl402/NumberFormat/test-option-roundingPriority.js","1ef6a6a86c030f005184665eb3b462e2eafe5b97274021825a14525271e02d6a"],
  ["test/intl402/NumberFormat/test-option-style.js","fa3618495896b23e17af031fbc0dbfa5f2b02671dfcf8f28519c015426bede0c"]
]);
export const intlTestStringSite = path => files.has(path);
export function intlTestStringMetadata(row,profile) {
  const {path} = row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,"intlTestString",path);
  const features = path.includes("/DurationFormat/") ? ["Intl.DurationFormat"] :
    path.endsWith("roundingPriority.js") ? ["Intl.NumberFormat-v3"] : [];
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],features,["testIntl.js"],["assert.js","sta.js","testIntl.js"],
      ["sloppy","strict"]],path);
}

const hidden = {noReturn:true};
function plan(path) {
  if (path.includes("localeMatcher"))
    return [["localeMatcher",["lookup","best fit"],"best fit",hidden]];
  switch (path.split("/").at(-1)) {
    case "test-option-usage.js":
      return [["usage",["sort","search"],"sort"]];
    case "test-option-sensitivity.js":
      return [["sensitivity",["base","accent","case","variant"],"variant"]];
    case "test-option-formatMatcher.js":
      return [["formatMatcher",["basic","best fit"],"best fit",hidden]];
    case "test-option-roundingPriority.js":
      return [["roundingPriority",["auto","morePrecision","lessPrecision"],"auto"]];
    case "test-option-style.js":
      return [["style",["decimal","percent","currency"],"decimal",{extra:{currency:{currency:"CNY"}}}]];
    case "test-option-currencyDisplay.js": {
      const values = ["code","symbol","name"];
      return [
        ["currencyDisplay",values,"symbol",{extra:{any:{style:"currency",currency:"XDR"}}}],
        ["currencyDisplay",values,undefined,hidden],
      ];
    }
    default: assert.fail(path);
  }
}

const object = Symbol("object input"), absent = Symbol("fallback");
function schedule([key,values,fallback,spec]) {
  const [first] = values;
  const list = [];
  const push = (input,expected,invalid=false) => {
    const extra = spec?.extra;
    const selected = extra && (extra[input] ?? extra.any);
    const props = input === absent ? {} : {[key]:input};
    list.push({input,options:{...props,...selected},expected,invalid});
  };
  for (const v of values) push(v,v);
  push(object,first);
  for (const invalid of ["invalidValue",-1,null,first.toUpperCase()]) push(invalid,undefined,true);
  if (!spec?.noReturn) push(absent,fallback);
  return list;
}

export function traceInvocation(ctx,path,helper,self,args,Ctor,current,seen) {
  const [key,values,fallback,spec] = current;
  assert.equal(args.length,spec ? 6 : 5,path);
  assert.equal(args[0],Ctor,path);
  assert.equal(args[1],key,path);
  assert.equal(args[2],"string",path);
  assert.equal(Object.getPrototypeOf(args[3]),ctx.Array.prototype,path);
  assert.deepEqual(Array.from(args[3]),values,path);
  assert.equal(args[4],fallback,path);
  if (spec) assert.deepEqual(JSON.parse(JSON.stringify(args[5])),spec,path);

  const rows = schedule(current), first = values[0];
  const events = ["slice"];
  if (spec?.extra) events.push("extra");
  events.push("convert");
  if (!spec?.noReturn) events.push("expected");
  events.push("case","case","case");
  let cursor = 0, receiver, marker, phase = "idle", index = 0;
  const fresh = (x,proto) => {
    assert.equal(Object.getPrototypeOf(x),proto,path);
    assert.ok(!seen.has(x),path);
    seen.add(x);
  };
  // The first element is read by slice, by the added object's method
  // during any extra-key lookup and option conversion, by String(value)
  // when the property is exposed, and by the uppercase mutation.
  args[3] = new Proxy(args[3],{get(list,name,target) {
    if (name === "0") {
      const action = phase === "construct" ? "convert" :
        cursor === 0 ? "slice" :
        cursor === values.length ? "extra" :
        index < events.length - 3 ? "expected" : "case";
      assert.equal(events[index++],action,path);
      assert.equal(cursor,action === "slice" ? 0 :
        action === "extra" || action === "convert" ? values.length : values.length + 1,path);
      assert.equal(phase,action === "convert" ? "construct" : "idle",path);
    }
    return Reflect.get(list,name,target);
  }});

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
      assert.deepEqual(Reflect.ownKeys(options),Object.keys(row.options),path);
      for (const [name,value] of Object.entries(row.options)) {
        if (value !== object) assert.equal(options[name],value,path);
        else {
          marker = options[name];
          fresh(marker,ctx.Object.prototype);
          assert.deepEqual(Reflect.ownKeys(marker),["toString"],path);
          assert.equal(typeof marker.toString,"function",path);
        }
      }
      let reads = 0;
      const before = index;
      const bag = new Proxy(options,{get(o,k,r) {
        if (k === key) {
          assert.equal(phase,"construct",path);
          assert.equal(reads++,0,path);
        }
        return Reflect.get(o,k,r);
      }});
      phase = "construct";
      try {
        receiver = Reflect.construct(fn,[undefined,bag],target);
      } catch (err) {
        assert.equal(row.invalid,true,path);
        assert.equal(reads,1,path);
        fresh(err,ctx.RangeError.prototype);
        assert.equal(err.name,"RangeError",path);
        cursor++;
        phase = "idle";
        throw err;
      }
      assert.equal(reads,1,path);
      assert.equal(index-before,row.input === object ? 1 : 0,path);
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
      const out = Reflect.apply(fn,instance,argv);
      fresh(out,ctx.Object.prototype);
      phase = "read";
      if (spec?.noReturn) {
        assert.ok(!Object.hasOwn(out,key),path);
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
      assert.deepEqual(Object.getOwnPropertyDescriptor(out,key),{
        value:rows[cursor].expected,writable:true,enumerable:true,configurable:true
      },path);
      return new Proxy(out,{get(o,k,r) {
        assert.equal(phase,"read",path);
        assert.equal(k,key,path);
        const value = Reflect.get(o,k,r);
        assert.equal(value,rows[cursor].expected,path);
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
    assert.equal(index,events.length,path);
    assert.ok(marker,path);
    return cursor;
  } finally {
    Object.defineProperty(proto,"resolvedOptions",resolve);
  }
}

export function traceIntlTestString(ctx,script,path) {
  assert.ok(files.has(path),path);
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
    assert.equal(count,invocations.reduce((n,r) => n + r[1].length + (r[3]?.noReturn ? 5 : 6),0),path);
    return count;
  } finally {
    Object.defineProperty(ctx,"testOption",original);
  }
}
