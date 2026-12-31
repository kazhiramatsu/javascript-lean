import assert from "node:assert/strict";
import { Script } from "node:vm";

// Called in a fresh realm only after the untouched Script has completed.
// Preserve each descriptor, changing just the callable to record its uses.
export function traceMembershipLoops(ctx,script,path) {
  const {O,F,H,symbol} = new Script(
    "({O:Object,F:Function.prototype,H:assert,symbol:Symbol.hasInstance})"
  ).runInContext(ctx,{timeout:1000});
  const proto = Object.getOwnPropertyDescriptor(O.prototype,"__proto__");
  assert.equal(typeof proto?.set,"function",path);
  const operations = [], owners = [], fresh = new Set();
  let receiver, inherited, switched = false, assertions = 0, common;
  Object.defineProperty(O.prototype,"__proto__",{...proto,set:new Proxy(proto.set,{
    apply(fn,self,args) {
      assert.equal(receiver,undefined,path);
      assert.equal(assertions,100,path);
      assert.equal(Object.getPrototypeOf(self),F,path);
      receiver = self;
      inherited = args[0];
      assert.equal(Object.getPrototypeOf(inherited),O.prototype,path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(self),inherited,path);
      assert.equal(self[symbol],undefined,path);
      return result;
    }
  })});
  O.defineProperty = new Proxy(O.defineProperty,{apply(fn,self,args) {
    const [owner,key,descriptor] = args, i = operations.length;
    assert.equal(self,O,path);
    assert.equal(key,symbol,path);
    assert.ok(i < 7 && !owners.includes(owner),path);
    assert.equal(descriptor.writable,i < 3 ? true : undefined,path);
    assert.equal(typeof descriptor.value,"function",path);
    if (i === 1) {
      assert.equal(owner,inherited,path);
      assert.equal(Object.getPrototypeOf(receiver),owner,path);
    } else {
      assert.equal(typeof owner,"function",path);
      assert.equal(Object.getPrototypeOf(owner),F,path);
    }
    owners.push(owner);
    operations.push(0);
    const value = new Proxy(descriptor.value,{apply(test,that,items) {
      assert.equal(items.length,1,path);
      assert.equal(that,i === 1 ? receiver : owner,path);
      const input = items[0];
      if (i === 0) {
        assert.equal(Object.getPrototypeOf(input),owner.prototype,path);
        assert.equal(input.x,1,path);
        assert.ok(!fresh.has(input),path);
        fresh.add(input);
      } else if (i === 1) {
        assert.equal(input,1,path);
        assert.equal(switched,false,path);
      } else {
        assert.equal(typeof input,"function",path);
        if (i >= 3) {
          common ??= input;
          assert.equal(input,common,path);
        }
      }
      const result = Reflect.apply(test,that,items);
      assert.equal(result,i !== 0,path);
      operations[i]++;
      return result;
    }});
    return Reflect.apply(fn,self,[owner,key,{...descriptor,value}]);
  }});
  O.setPrototypeOf = new Proxy(O.setPrototypeOf,{apply(fn,self,args) {
    assert.equal(self,O,path);
    assert.equal(switched,false,path);
    assert.equal(args[0],receiver,path);
    assert.equal(args[1],F,path);
    assert.equal(Object.getPrototypeOf(receiver),inherited,path);
    assert.equal(operations[1],10000,path);
    const result = Reflect.apply(fn,self,args);
    assert.equal(result,receiver,path);
    assert.equal(Object.getPrototypeOf(receiver),F,path);
    assert.equal(receiver[symbol],F[symbol],path);
    switched = true;
    return result;
  }});
  H.sameValue = new Proxy(H.sameValue,{apply(fn,self,args) {
    const wanted = assertions < 100 ? false :
      assertions === 100 ? 10000 : assertions === 101 ? 30000 : true;
    assert.equal(self,H,path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],wanted,path);
    assert.equal(args[1],wanted,path);
    assertions++;
    return Reflect.apply(fn,self,args);
  }});
  assert.equal(script.runInContext(ctx,{timeout:4000}),undefined,path);
  assert.equal(assertions,50111,path);
  assert.equal(switched,true,path);
  assert.equal(fresh.size,100,path);
  assert.deepEqual(operations,[100,10000,10001,10002,10002,10002,10002],path);
}
