// Observe the real segment creation chain in a second independent realm.
// Containing's receiver check runs before any index conversion.
import assert from "node:assert/strict";

const root = "test/intl402/Segmenter/prototype/segment/";
const paths = ["containing/branding.js","containing/length.js","containing/name.js",
  "containing/prop-desc.js","name_of_symbol_iterator.js"];

export function traceIntlSegments(ctx,script,path) {
  const name = path.slice(root.length);
  assert.ok(path.startsWith(root) && paths.includes(name),path);
  const kind = name === "containing/name.js" ? "name"
    : name === "containing/length.js" ? "length" : undefined;
  const ctor = ctx.Intl.Segmenter, holder = ctor.prototype;
  const segment = Object.getOwnPropertyDescriptor(holder,"segment");
  const stamp = Reflect.apply(segment.value,new ctor(),[""]);
  const base = Object.getPrototypeOf(stamp);
  assert.equal(Object.getPrototypeOf(base),ctx.Object.prototype,path);
  const member = Object.getOwnPropertyDescriptor(base,"containing");
  assert.deepEqual(member,{value:member.value,configurable:true,enumerable:false,writable:true},path);
  const original = member.value;
  assert.equal(typeof original,"function",path);
  const key = ctx.Symbol.iterator;
  assert.equal(key,Symbol.iterator,path);
  assert.equal(base[key].name,"[Symbol.iterator]",path);
  for (const [k,v] of [["length",1],["name","containing"]]) {
    assert.deepEqual(Object.getOwnPropertyDescriptor(original,k),
      {value:v,writable:false,enumerable:false,configurable:true},path);
  }
  let result;
  const seen = [];
  const segmentMethod = new Proxy(segment.value,{
    apply(fn,self,args) {
      assert.equal(result,undefined,path);
      assert.equal(Object.getPrototypeOf(self),holder,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],name === "containing/branding.js" ||
        name === "name_of_symbol_iterator.js" ? "123" : "",path);
      result = Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(result),base,path);
      return result;
    },
  });
  const fail = new Proxy(original,{
    apply(fn,self,args) {
      if (self === result) {
        assert.equal(args.length,1,path);
        assert.equal(args[0],-1,path);
        const output = Reflect.apply(fn,self,args);
        assert.equal(output,undefined,path);
        seen.push("ok");
        return output;
      }
      assert.equal(args.length,0,path);
      try {
        return Reflect.apply(fn,self,args);
      } catch (error) {
        assert.equal(Object.getPrototypeOf(error),ctx.TypeError.prototype,path);
        if (typeof self === "symbol") {
          assert.equal(self.description,undefined,path);
          seen.push("symbol");
        } else if (self && Object.getPrototypeOf(self) === ctx.Object.prototype && self !== holder) {
          assert.deepEqual(Reflect.ownKeys(self),[],path);
          seen.push("ordinary");
        } else seen.push(self);
        throw error;
      }
    },
  });
  const branding = name === "containing/branding.js";
  try {
    Object.defineProperty(holder,"segment",{...segment,value:segmentMethod});
    if (branding) Object.defineProperty(base,"containing",{...member,value:fail});
    const value = script.runInContext(ctx,{timeout:1500});
    assert.equal(value,kind ? true : undefined,path);
    assert.ok(result,path);
    if (kind) assert.equal(Object.hasOwn(original,kind),false,path);
    if (branding) {
      const expected = [undefined,null,true,"","symbol",1,"ordinary",ctor,holder,"ok"];
      assert.equal(seen.length,expected.length,path);
      expected.forEach((x,i) => assert.equal(seen[i],x,path));
    }
  } finally {
    Object.defineProperty(holder,"segment",segment);
    if (branding) Object.defineProperty(base,"containing",member);
  }
  // A wrong brand short-circuits before ToIntegerOrInfinity.
  let touches = 0;
  const index = { valueOf(){ touches++; return -1; } };
  assert.throws(() => Reflect.apply(original,holder,[index]),ctx.TypeError,path);
  assert.equal(touches,0,path);
  assert.equal(Reflect.apply(original,result,[index]),undefined,path);
  assert.equal(touches,1,path);
}
