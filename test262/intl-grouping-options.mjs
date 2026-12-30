import assert from "node:assert/strict";

const files = new Map([
  ["test/intl402/NumberFormat/test-option-useGrouping-extended.js","5f0dbd031dccf1e93b9e0d85c5f766f57ba63bf3302afe6a956daa39ddd47249"],
  ["test/intl402/NumberFormat/test-option-useGrouping.js","27420d7c97fd6595d5ae4555857c189f526b60258566935b351d3f0f18b45d17"]
]);
export const intlGroupingOptionsSite = path => files.has(path);
export function intlGroupingOptionsMetadata(row,profile) {
  const {path} = row;
  assert.ok(files.has(path),path);
  assert.equal(profile,"intlGroupingOptions",path);
  assert.equal(row.sha256,files.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.NumberFormat-v3"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

const missing = Symbol("missing"), empty = Symbol("{}");
const unsupported = "Throws RangeError when useGrouping value is not supported";

function plan(extended) {
  if (extended) {
    const rows = [];
    for (const compact of [false,true]) {
      for (const input of [missing,undefined,"auto",true,"always",false,null,"min2"]) {
        const shown = input === missing ? "(omitted)" : typeof input === "string" ?
          JSON.stringify(input) : String(input);
        const expected = input === missing || input === undefined ?
          (compact ? "min2" : "auto") : input === true ? "always" : input || false;
        rows.push({input,compact,expected,message:(compact ? "compact, " : "") + shown});
      }
    }
    for (const input of ["false","true"]) rows.push({input,expected:"auto",message:"use fallback value"});
    return rows;
  }
  return [
    ...["min2","auto","always"].map(input => ({input,expected:input})),
    {input:true,expected:"always"},{input:false,expected:false},
    ...[undefined,"true","false"].map(input => ({input,expected:"auto"})),
    ...[0,null,""].map(input => ({input,expected:false})),
    ...[42,"MIN2",empty,"True","TRUE","FALSE","False","Undefined","undefined"]
      .map(input => ({input,invalid:true})),
  ];
}

export function traceIntlGroupingOptions(ctx,script,path) {
  assert.ok(files.has(path),path);
  const extended = path.endsWith("-extended.js"), rows = plan(extended);
  const undo = [], objects = new Set(), errors = new Set(), records = new Set(), bags = new Set();
  const proto = ctx.Intl.NumberFormat.prototype;
  let cursor = 0, phase = "idle", receiver;
  function patch(owner,key,traps) {
    const d = Object.getOwnPropertyDescriptor(owner,key);
    const proxy = new Proxy(d.value,traps);
    Object.defineProperty(owner,key,{...d,value:proxy});
    undo.push(() => Object.defineProperty(owner,key,d));
    return proxy;
  }
  try {
    const wrap = patch(ctx.Intl,"NumberFormat",{
      apply() { assert.fail(path); },
      construct(fn,args,target) {
        const row = rows[cursor];
        assert.equal(phase,row.invalid ? "thunk" : "idle",path);
        assert.equal(target,wrap,path);
        assert.equal(args.length,2,path);
        assert.equal(args[0],undefined,path);
        const bag = args[1];
        assert.equal(Object.getPrototypeOf(bag),ctx.Object.prototype,path);
        assert.ok(!bags.has(bag),path);
        bags.add(bag);
        assert.deepEqual(Reflect.ownKeys(bag),[...(row.compact ? ["notation"] : []),
          ...(row.input === missing ? [] : ["useGrouping"])],path);
        if (row.compact) assert.equal(bag.notation,"compact",path);
        if (row.input === empty) {
          assert.equal(Object.getPrototypeOf(bag.useGrouping),ctx.Object.prototype,path);
          assert.deepEqual(Reflect.ownKeys(bag.useGrouping),[],path);
        } else if (row.input !== missing) assert.equal(bag.useGrouping,row.input,path);
        try {
          receiver = Reflect.construct(fn,args,target);
        } catch (error) {
          assert.ok(row.invalid,path);
          assert.equal(Object.getPrototypeOf(error),ctx.RangeError.prototype,path);
          assert.ok(!errors.has(error),path);
          errors.add(error);
          phase = "caught";
          throw error;
        }
        assert.ok(!row.invalid,path);
        assert.equal(Object.getPrototypeOf(receiver),proto,path);
        assert.ok(!objects.has(receiver),path);
        objects.add(receiver);
        phase = "read";
        return receiver;
      }
    });
    patch(proto,"resolvedOptions",{apply(fn,self,args) {
      assert.equal(phase,"read",path);
      assert.equal(self,receiver,path);
      assert.equal(args.length,0,path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(result),ctx.Object.prototype,path);
      assert.ok(!records.has(result),path);
      records.add(result);
      assert.deepEqual(Object.getOwnPropertyDescriptor(result,"useGrouping"),{
        value:rows[cursor].expected, writable:true, enumerable:true, configurable:true
      },path);
      phase = "same";
      return result;
    }});
    patch(ctx.assert,"sameValue",{apply(fn,self,args) {
      assert.equal(self,ctx.assert,path);
      assert.equal(phase,"same",path);
      const {expected,message} = rows[cursor];
      assert.deepEqual(Array.from(args),[expected,expected,...(extended ? [message] : [])],path);
      const result = Reflect.apply(fn,self,args);
      cursor++;
      phase = "idle";
      return result;
    }});
    patch(ctx.assert,"throws",{apply(fn,self,args) {
      assert.equal(phase,"idle",path);
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,3,path);
      assert.ok(rows[cursor].invalid,path);
      assert.equal(args[0],ctx.RangeError,path);
      assert.equal(typeof args[1],"function",path);
      assert.equal(args[2],unsupported,path);
      phase = "thunk";
      const result = Reflect.apply(fn,self,args);
      assert.equal(phase,"caught",path);
      cursor++;
      phase = "idle";
      return result;
    }});
    assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
    assert.equal(phase,"idle",path);
    assert.equal(cursor,extended ? 18 : 20,path);
    assert.equal(bags.size,cursor,path);
    assert.equal(records.size,objects.size,path);
    assert.equal(errors.size,extended ? 0 : 9,path);
    assert.equal(records.size + errors.size,cursor,path);
    return cursor;
  } finally {
    for (const restore of undo.reverse()) restore();
  }
}
