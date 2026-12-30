import assert from "node:assert/strict";

const files = new Map([
  ["test/intl402/Collator/prototype/compare/bound-compare-stored-in-instance.js","b8f4ac2246ec3e8afd9a8c9e29c7e355fbe042e729355c9b444ca64bb8f377e9"],
  ["test/intl402/Collator/prototype/compare/compare-function-length.js","a4fd67b48964522c6b318e6f4b403e0b42e559c68845cd2e4060a926f3dd42c2"],
  ["test/intl402/Collator/prototype/compare/compare-function-name.js","460488233c766f122280dfd1f71e1354fd23d50b3a2ec70ce0c73de2b14e1920"],
  ["test/intl402/Collator/prototype/compare/compare-function-property-order.js","6003642b02896ed04e5e9aaedee96578058fe13526da0917f708e6c0a549a01a"],
  ["test/intl402/Collator/prototype/constructor/value.js","a706357f0bffbffce00fed5b2b272bdbbce234ddf9c6007d4ec92805cf7ff5e0"],
  ["test/intl402/DateTimeFormat/prototype/constructor/value.js","dc0379fad21b3ce50449afffb49dc5075fb262e60915ba072a431d0cf32dada9"],
  ["test/intl402/DateTimeFormat/prototype/format/bound-format-stored-in-instance.js","127dc733bb60e7c914d10c6f5535ef50e68ebd7042766ada678097ab1525a148"],
  ["test/intl402/DateTimeFormat/prototype/format/format-function-length.js","434457a7b23d1a61eed00644f745d0bf455e54508cb2317bc3a70a91d037e2c8"],
  ["test/intl402/DateTimeFormat/prototype/format/format-function-name.js","a162c705e9d5986d10c22cc519f7fe0c0cfae8655c94704f54a96bec6c715626"],
  ["test/intl402/DateTimeFormat/prototype/format/format-function-property-order.js","d8b5046b95d4353456af7ae3edeb67cc90ca31dfa28d16b61e517f64fb20630d"],
  ["test/intl402/DurationFormat/prototype/constructor/value.js","f4d6feb9baa3784a8db6381677b1e841cc90bdd5113dcd23641e322ebd357204"],
  ["test/intl402/NumberFormat/prototype/constructor/value.js","bf0d5fda6e2d9d46d2f9dec0a150e0665b26179b9d74a5ecf1d1f2cd6fe1ba87"],
  ["test/intl402/NumberFormat/prototype/format/bound-format-stored-in-instance.js","dbe59c886f89131a96bbfba46d85f5b033a627ebef35227931221390c3738348"],
  ["test/intl402/NumberFormat/prototype/format/format-function-length.js","a48b6a6cf729e82a4075f198396ba70620a37b38858d301a37eb89607dec03dd"],
  ["test/intl402/NumberFormat/prototype/format/format-function-name.js","1cfb00ac55f63357a2f891e5007cc3e05e42a554849ca556b98157777c8d560c"],
  ["test/intl402/NumberFormat/prototype/format/format-function-property-order.js","4cb3f48cacd6cf6031f68f37b70c8776ffcc362a2726cd522dd452898e954fcc"]
]);
export const intlBoundFieldsSite = path => files.has(path);
function kind(path) {
  if (path.endsWith("/constructor/value.js")) return "constructor";
  if (path.endsWith("-stored-in-instance.js")) return "cache";
  if (path.endsWith("-property-order.js")) return "order";
  return path.endsWith("-name.js") ? "name" : "length";
}
export function intlBoundFieldsMetadata(row,profile) {
  const {path} = row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  const k = kind(path);
  const property = k === "name" || k === "length";
  const includes = property ? ["propertyHelper.js"] : k === "order" ? ["compareArray.js"] : [];
  const features = path.includes("/DurationFormat/") ? ["Intl.DurationFormat"] : [];
  assert.equal(profile,"intlBoundFields" + (property ? "Property" : k === "order" ? "Array" : ""),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],features,includes,["assert.js","sta.js",...includes],["sloppy","strict"]],path);
}

export function traceIntlBoundFields(ctx,script,path) {
  assert.ok(files.has(path),path);
  const type = kind(path), family = path.split("/")[2];
  const Ctor = ctx.Intl[family], proto = Ctor.prototype, undo = [];
  const k = family === "Collator" ? "compare" : "format";
  const n = family === "Collator" ? 2 : 1;
  const label = family === "Collator" ? "collator" :
    family === "DateTimeFormat" ? "date time formatter" : "number formatter";
  const fields = {length:n,name:""};
  const instances = [], functions = [];
  let lookups = 0, checks = 0, keys;
  const patch = (o,name,traps,field="value") => {
    const d = Object.getOwnPropertyDescriptor(o,name);
    const proxy = new Proxy(d[field],traps);
    Object.defineProperty(o,name,{...d,[field]:proxy});
    undo.push(() => Object.defineProperty(o,name,d));
    return proxy;
  };
  try {
    if (type === "constructor") {
      patch(ctx.assert,"sameValue",{apply(fn,self,args) {
        assert.equal(self,ctx.assert,path);
        assert.equal(checks++,0,path);
        assert.equal(args.length,3,path);
        assert.equal(args[0],Ctor,path);
        assert.equal(args[1],Ctor,path);
        assert.equal(args[2],"Intl."+family+".prototype.constructor is not the same as Intl."+family,path);
        return Reflect.apply(fn,self,args);
      }});
      assert.equal(Object.getOwnPropertyDescriptor(proto,"constructor").value,Ctor,path);
      assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
      assert.equal(checks,1,path);
      return checks;
    }
    const wrapped = patch(ctx.Intl,family,{
      apply() { assert.fail(path); },
      construct(fn,args,target) {
        assert.equal(target,wrapped,path);
        assert.equal(args.length,0,path);
        assert.equal(lookups,instances.length === 0 ? 0 : 2,path);
        assert.equal(checks,instances.length === 0 ? 0 : 2,path);
        const object = Reflect.construct(fn,args,target);
        assert.equal(Object.getPrototypeOf(object),proto,path);
        assert.ok(!instances.includes(object),path);
        instances.push(object);
        return object;
      }
    });
    patch(proto,k,{apply(fn,self,args) {
      const i = lookups < 2 ? 0 : 1;
      assert.ok(instances[i],path);
      assert.equal(instances[i],self,path);
      assert.equal(lookups++,checks,path);
      assert.equal(args.length,0,path);
      const bound = Reflect.apply(fn,self,args);
      assert.equal(typeof bound,"function",path);
      assert.equal(Object.getPrototypeOf(bound),ctx.Function.prototype,path);
      if (functions[i]) assert.equal(bound,functions[i],path);
      else {
        assert.ok(!functions.includes(bound),path);
        functions.push(bound);
      }
      return bound;
    }},"get");
    if (type === "cache") {
      patch(ctx.assert,"sameValue",{apply(fn,self,args) {
        assert.equal(self,ctx.assert,path);
        assert.equal(lookups,checks+1,path);
        assert.equal(args.length,3,path);
        if (checks === 0) {
          assert.equal(args[0],"function",path);
          assert.equal(args[1],"function",path);
          assert.equal(args[2],k+" getter returns a function object",path);
        } else {
          assert.equal(checks,1,path);
          assert.equal(args[0],functions[0],path);
          assert.equal(args[1],functions[0],path);
          assert.equal(args[2],k+" getter returns the same bound "+k+" function",path);
        }
        checks++;
        return Reflect.apply(fn,self,args);
      }});
      patch(ctx.assert,"notSameValue",{apply(fn,self,args) {
        assert.equal(self,ctx.assert,path);
        assert.equal(lookups,3,path);
        assert.equal(checks++,2,path);
        assert.equal(args.length,3,path);
        assert.equal(args[0],functions[1],path);
        assert.equal(args[1],functions[0],path);
        assert.equal(args[2],k+" functions are bound to a single "+label,path);
        return Reflect.apply(fn,self,args);
      }});
    } else if (type === "order") {
      patch(ctx.Object,"getOwnPropertyNames",{apply(fn,self,args) {
        assert.equal(self,ctx.Object,path);
        assert.equal(args.length,1,path);
        assert.equal(args[0],functions[0],path);
        assert.equal(keys,undefined,path);
        keys = Reflect.apply(fn,self,args);
        assert.equal(Object.getPrototypeOf(keys),ctx.Array.prototype,path);
        assert.deepEqual(Array.from(keys),["length","name"],path);
        return keys;
      }});
      patch(ctx.assert,"compareArray",{apply(fn,self,args) {
        assert.equal(self,ctx.assert,path);
        assert.equal(checks++,0,path);
        assert.equal(args.length,2,path);
        assert.equal(args[0],keys,path);
        assert.notEqual(args[1],keys,path);
        assert.ok(Array.isArray(args[1]),path);
        assert.deepEqual(Array.from(args[1]),["length","name"],path);
        return Reflect.apply(fn,self,args);
      }});
    } else {
      patch(ctx,"verifyProperty",{apply(fn,self,args) {
        assert.equal(checks++,0,path);
        assert.equal(args.length,3,path);
        assert.equal(args[0],functions[0],path);
        assert.equal(args[1],type,path);
        const d = {value:fields[type],writable:false,enumerable:false,configurable:true};
        assert.deepEqual({...args[2]},d,path);
        assert.deepEqual(Object.getOwnPropertyDescriptor(functions[0],type),d,path);
        const result = Reflect.apply(fn,self,args);
        assert.equal(result,true,path);
        assert.ok(!Object.hasOwn(functions[0],type),path);
        return result;
      }});
    }
    const completion = script.runInContext(ctx,{timeout:2000});
    assert.equal(completion,type === "length" || type === "name" ? true : undefined,path);
    assert.equal(instances.length,type === "cache" ? 2 : 1,path);
    assert.equal(functions.length,instances.length,path);
    assert.equal(lookups,type === "cache" ? 3 : 1,path);
    assert.equal(checks,lookups,path);
    return checks;
  } finally {
    for (const restore of undo.reverse()) restore();
  }
}
