import assert from "node:assert/strict";
import test from "node:test";

// Compare the inherited access path in Test262ApplyEffectsMutation.
// An abrupt read at 1 leaves both the index-2 accessor and target untouched.
function collect(stop, reflect) {
  const token = {};
  const seen = [];
  const calls = [];
  const parent = { get 1() {
    seen.push([1,this]);
    if (this.mark !== "b") throw new TypeError();
    if (stop) throw token;
    this[2] = "new";
    return 4;
  } };
  const args = {
    __proto__: parent, mark: "r",
    get length() { seen.push(["length",this]); return 3.9; },
    get 0() { seen.push([0,this]); this.mark = "b"; return 2; }
  };
  if (stop) {
    Object.defineProperty(args,"2",{
      get() { seen.push([2,this]); throw new TypeError(); },
      enumerable: true, configurable: true,
    });
  } else args[2] = "old";
  function target(x,y,z) {
    "use strict";
    calls.push([this,x,y,z]);
  }
  let result, error;
  try {
    if (reflect) result = Reflect.apply(target,null,args);
    else result = target.apply(null,args);
  } catch (e) { error = e; }
  return {seen,calls,result,error,token,args};
}

for (const reflect of [false,true]) {
  const name = reflect ? "Reflect.apply" : "Function.prototype.apply";
  for (const stop of [false,true]) {
    test(name + (stop ? " propagates the token" : " sees an inherited getter's writes"), () => {
      const {seen,calls,result,error,token,args} = collect(stop,reflect);
      assert.deepEqual(seen.map(([key])=>key), ["length",0,1]);
      for (const [,receiver] of seen) assert.equal(receiver,args);
      assert.equal(args.mark,"b");
      assert.equal(result,undefined);
      assert.equal(error,stop ? token : undefined);
      assert.deepEqual(calls,stop ? [] : [[null,2,4,"new"]]);
    });
  }
}
