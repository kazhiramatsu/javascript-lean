import assert from "node:assert/strict";
import { makeObserver, sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/class/parenExprToString.js",{"sha256":"d1df0e11841cfe01a3e86336ff6383741b583b78ec2de92b662f9c6392075822","kind":"parentheses","probes":2,"profile":"smClassText"}],
]);

export const smClassText = makeObserver(cases,(ctx,{path},mode,spec) => {
  const expected = "class {}";
  const finish = sameChecks(ctx,path,Array(spec.probes).fill([expected,expected]));
  const proto = ctx.Function.prototype;
  const builtin = proto.toString;
  const seen = new Set();
  proto.toString = new Proxy(builtin,{apply(fn,self,args) {
    assert.equal(args.length,0,path);
    assert.equal(Object.getPrototypeOf(self),proto,path);
    assert.equal(Object.hasOwn(self,"toString"),false,path);
    assert.equal(self.name,"",path);
    assert.equal(self.length,0,path);
    assert.equal(self.prototype.constructor,self,path);
    assert.equal(Object.getPrototypeOf(self.prototype),ctx.Object.prototype,path);
    assert.ok(!seen.has(self) && !seen.has(self.prototype),path);
    seen.add(self);
    seen.add(self.prototype);
    const text = Reflect.apply(fn,self,args);
    assert.equal(text,expected,path);
    return text;
  }});
  return output => {
    proto.toString = builtin;
    finish();
    assert.equal(output,undefined,path);
    assert.equal(seen.size,4,path);
  };
});
