import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
  ["propertyHelper.js","e2c648048dd2e51b393f1a65391d7348e148ac3646b38f34ae169790f513692e"],
]);

const directory = /^test\/built-ins\/TypedArrayConstructors\/internals\/DefineOwnProperty\/(BigInt\/)?(key-is-not-canonical-index|key-is-not-numeric-index|key-is-symbol|non-extensible-new-key|non-extensible-redefine-key|this-is-not-extensible)\.js$/;
const labels = ["1.0","+1","1000000000000000000000","0.0000001"];
const dynamicFactories = new Set(["bound makeResizableArrayBuffer","bound makeGrownArrayBuffer","bound makeShrunkArrayBuffer"]);

export function typedDefineProfile(path) {
  const stem = directory.exec(path)?.[2];
  if (!stem) return;
  if (stem === "key-is-not-canonical-index") return "typedDefineNumeric";
  if (stem === "non-extensible-new-key" || stem === "this-is-not-extensible") return "typedDefineClosed";
  return "typedDefineOrdinary";
}

export function typedDefineMetadata(row,profile) {
  const [,family,stem] = directory.exec(row.path) ?? [];
  assert.ok(stem && profile === typedDefineProfile(row.path),row.path);
  const symbol = stem === "key-is-symbol" || stem === "this-is-not-extensible";
  const features = [...(family ? ["BigInt"] : []),"Reflect",...(symbol ? ["Symbol"] : []),"TypedArray"];
  const includes = profile === "typedDefineClosed" ? ["testTypedArray.js"] : ["testTypedArray.js","propertyHelper.js"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,includes,["assert.js","sta.js",...includes]],row.path);
}

export function typedDefinePlan(row,source,harness,profile) {
  typedDefineMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),helpers.get(name),name);
  const [,family,stem] = directory.exec(row.path);
  return ctx => observe(ctx,row.path,!!family,stem,profile);
}

// Expected observations on one freshly constructed view. A successful
// verifyConfigurable deletes the tested property. A successful write
// probe puts its old value back.
function actions(stem,index,big) {
  const def = (key,descriptor,expected = true) => ["defineProperty",key,descriptor,expected];
  const probe = (key,...names) => names.map(name => ["verify"+name,key]);
  const desc = key => ["Object",key];
  const close = ["preventExtensions"];
  const value = {value:42};
  const methods = {get:1,set:1,enumerable:false,configurable:true};
  const initial = "foo", next = "bar";
  switch (stem) {
    case "key-is-not-numeric-index":
      return [def(initial,value),...probe(initial,"NotWritable","NotConfigurable","NotEnumerable"),
        def(next,methods),desc(next),...probe(next,"NotEnumerable","Configurable")];
    case "key-is-symbol":
      return [def("#foo",{...value,configurable:true}),...probe("#foo","NotWritable","NotEnumerable","Configurable"),
        def("#bar",{get:1,set:1,enumerable:true}),desc("#bar"),...probe("#bar","NotConfigurable")];
    case "non-extensible-redefine-key":
      return [close,def(initial,value),...probe(initial,"Enumerable","Writable","Configurable"),
        def(next,{...methods,configurable:false}),desc(next),...probe(next,"NotEnumerable","NotConfigurable")];
    case "non-extensible-new-key":
      return [close,def(initial,value,false),desc(initial),def(next,methods,false),desc(next)];
    case "this-is-not-extensible":
      return [close,def(initial,value,false),["Reflect",initial],def("#1",value,false),["Reflect","#1"]];
    case "key-is-not-canonical-index": {
      const key = labels[Math.floor(index/4)];
      const data = {value:big ? 42n : 42,writable:true,configurable:true};
      const accessor = {...methods,enumerable:true,configurable:false};
      return [
        [def(key,data),...probe(key,"NotEnumerable","Writable","Configurable")],
        [def(key,accessor),desc(key),...probe(key,"Enumerable","NotConfigurable")],
        [close,def(key,data,false),desc(key)],
        [close,def(key,accessor,false),desc(key)],
      ][index%4];
    }
    default: assert.fail(stem);
  }
}

function observe(ctx,path,big,stem,profile) {
  const numerical = profile === "typedDefineNumeric";
  const fixed = stem !== "key-is-symbol" && stem !== "key-is-not-numeric-index";
  const roster = factoryRoster(ctx,big).filter(item => !fixed || !dynamicFactories.has(item.name));
  const helper = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const cells = numerical ? [] : big ? [42n,43n] : [42,43];
  const views = new Set(), symbols = new Set();
  const data = (value,writable,enumerable,configurable) => ({value,writable,enumerable,configurable});
  const own = Object.getOwnPropertyDescriptor;
  let calls = 0, cursor = 0, active;
  let sharedAccessor, sharedData;

  function finish() {
    if (!active.view) return;
    const {view,steps,props} = active;
    assert.equal(steps.length,0,path);
    assert.equal(Object.isExtensible(view),!active.closed,path);
    assert.deepEqual(Array.from(view),cells,path);
    assert.equal(view.length,cells.length,path);
    assert.equal(view[cells.length],undefined,path);
    const extra = Reflect.ownKeys(view).slice(cells.length);
    assert.deepEqual(extra,Array.from(props.keys()),path);
    for (const [key,desc] of props) assert.deepEqual(own(view,key),desc,path);
    active.view = undefined;
  }
  function step(kind,key) {
    const [name,expected,desc,result] = active.steps.shift() ?? [];
    assert.equal(name,kind,path);
    if (expected?.startsWith("#")) {
      if (kind === "defineProperty") {
        assert.equal(typeof key,"symbol",path);
        assert.equal(key.description,expected.slice(1),path);
        assert.equal(Symbol.keyFor(key),undefined,path);
        assert.ok(!symbols.has(key),path);
        symbols.add(key);
        active.keys.set(expected,key);
      }
      assert.equal(key,active.keys.get(expected),path);
    } else assert.equal(key,expected,path);
    return [desc,result];
  }
  function intercept(holder,method,inspect) {
    holder[method] = new Proxy(holder[method],{
      apply(fn,self,args) {
        if (!active?.view || args[0] !== active.view) return Reflect.apply(fn,self,args);
        return inspect(args,() => Reflect.apply(fn,self,args));
      }
    });
  }
  intercept(ctx.Object,"preventExtensions",([view],call) => {
    step("preventExtensions");
    assert.ok(fixed && Object.isExtensible(view),path);
    if (stem === "non-extensible-redefine-key") {
      for (const key of ["foo","bar"]) {
        const prior = data(true,true,true,true);
        assert.deepEqual(own(view,key),prior,path);
        active.props.set(key,prior);
      }
    }
    const result = call();
    assert.equal(result,view,path);
    assert.equal(Object.isExtensible(view),false,path);
    active.closed = true;
    return result;
  });
  intercept(ctx.Reflect,"defineProperty",([view,key,attr],call) => {
    const [input,expected] = step("defineProperty",key);
    const old = active.props.get(key);
    assert.deepEqual(own(view,key),old,path);
    if ("get" in input) {
      assert.equal(typeof attr.get,"function",path);
      assert.equal(typeof attr.set,"function",path);
      assert.notEqual(attr.get,attr.set,path);
      input.get = attr.get;
      input.set = attr.set;
      if (numerical) {
        sharedAccessor ??= attr;
        assert.equal(attr,sharedAccessor,path);
      }
    } else if (numerical) {
      if (big) {
        if (active.count%4 === 1) active.groupData = attr;
        assert.equal(active.groupData,attr,path);
      } else {
        sharedData ??= attr;
        assert.equal(sharedData,attr,path);
      }
    }
    assert.deepEqual({...attr},input,path);
    const result = call();
    assert.equal(result,expected,path);
    if (expected) {
      const base = "value" in attr ? {writable:old?.writable ?? false} : {};
      active.props.set(key,{...base,enumerable:old?.enumerable ?? false,
        configurable:old?.configurable ?? false,...attr});
    }
    assert.deepEqual(own(view,key),active.props.get(key),path);
    return result;
  });
  for (const kind of ["Object","Reflect"]) {
    intercept(ctx[kind],"getOwnPropertyDescriptor",([view,key],call) => {
      step(kind,key);
      const result = call();
      const expected = active.props.get(key);
      assert.deepEqual(result && {...result},expected,path);
      assert.deepEqual(own(view,key),expected,path);
      return result;
    });
  }
  if (profile !== "typedDefineClosed") {
    for (const name of ["Writable","Enumerable","Configurable","NotWritable","NotEnumerable","NotConfigurable"]) {
      intercept(ctx,"verify"+name,([view,key],call) => {
        step("verify"+name,key);
        assert.deepEqual(own(view,key),active.props.get(key),path);
        const result = call();
        if (name === "Configurable") assert.ok(active.props.delete(key),path);
        assert.deepEqual(own(view,key),active.props.get(key),path);
        return result;
      });
    }
  }
  ctx[helper] = new Proxy(ctx[helper],{
    apply(fn,self,args) {
      assert.equal(++calls,1,path);
      assert.equal(args.length,fixed ? 4 : 1,path);
      if (fixed) {
        assert.equal(args[1],null,path);
        assert.equal(args[2],null,path);
        assert.deepEqual(Array.from(args[3]),["resizable"],path);
      }
      args[0] = new Proxy(args[0],{
        apply(body,that,pair) {
          const item = roster[cursor++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],item.ctor,path);
          assert.equal(pair[1].name,item.name,path);
          active = {count:0,ready:false};
          const factory = new Proxy(pair[1],{
            apply(make,receiver,input) {
              finish();
              assert.equal(active.ready,false,path);
              assert.equal(input.length,1,path);
              if (numerical) assert.equal(input[0],0,path);
              else assert.deepEqual(Array.from(input[0]),cells,path);
              active.arg = Reflect.apply(make,receiver,input);
              active.ready = true;
              return active.arg;
            }
          });
          const ctor = new Proxy(pair[0],{
            construct(ta,input) {
              assert.ok(active.ready,path);
              assert.equal(input.length,1,path);
              assert.equal(input[0],active.arg,path);
              const view = Reflect.construct(ta,input,ta);
              assert.equal(Object.getPrototypeOf(view),ta.prototype,path);
              assert.equal(Object.isExtensible(view),true,path);
              assert.deepEqual(Array.from(view),cells,path);
              assert.ok(!views.has(view),path);
              views.add(view);
              active.ready = false;
              active.view = view;
              active.closed = false;
              active.steps = actions(stem,active.count++,big);
              active.keys = new Map();
              active.props = new Map();
              return view;
            }
          });
          const result = Reflect.apply(body,that,[ctor,factory]);
          finish();
          assert.equal(active.ready,false,path);
          assert.equal(active.count,numerical ? labels.length*4 : 1,path);
          active = undefined;
          return result;
        }
      });
      return Reflect.apply(fn,self,args);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(active,undefined,path);
    assert.deepEqual([calls,cursor],[1,roster.length],path);
  };
}
