import assert from "node:assert/strict";

// Use the dedicated second initialized realm. The two native probes
// must receive the same reference and preserve the same prototype.
export function traceIntlInstance(ctx,script,path) {
  const [,,service,file] = path.split("/");
  const ctor = ctx.Intl[service];
  const parent = Object.getOwnPropertyDescriptor(ctx.Object,"getPrototypeOf");
  const test = Object.getOwnPropertyDescriptor(ctx.Object,"isExtensible");
  const steps = [];
  let selected;
  const observe = (desc,name) => ({
    ...desc,
    value:new Proxy(desc.value,{
      apply(fn,self,args) {
        assert.equal(self,ctx.Object,path);
        assert.equal(args.length,1,path);
        const [value] = args;
        if (selected === undefined) selected = value;
        assert.equal(selected,value,path);
        steps.push(name);
        return Reflect.apply(fn,self,args);
      },
    }),
  });
  try {
    Object.defineProperty(ctx.Object,"getPrototypeOf",observe(parent,"parent"));
    Object.defineProperty(ctx.Object,"isExtensible",observe(test,"extensible"));
    assert.equal(script.runInContext(ctx,{timeout:1000}),undefined,path);
  } finally {
    Object.defineProperty(ctx.Object,"getPrototypeOf",parent);
    Object.defineProperty(ctx.Object,"isExtensible",test);
  }
  if (file === "proto.js") {
    assert.deepEqual(steps,["parent"],path);
    assert.equal(selected,ctor,path);
    assert.equal(ctx.proto,ctx.Function.prototype,path);
    return;
  }
  assert.equal(selected,ctx.obj,path);
  assert.equal(Object.getPrototypeOf(selected),ctor.prototype,path);
  assert.equal(Object.isExtensible(selected),true,path);
  assert.equal(typeof Reflect.apply(ctor.prototype.resolvedOptions,selected,[]).locale,"string",path);
  if (file === "instance-extensible.js") assert.deepEqual(steps,["extensible"],path);
  else {
    assert.equal(file,"instance-proto-and-extensible.js",path);
    assert.deepEqual(steps,["parent","extensible"],path);
    assert.equal(ctx.actualPrototype,ctor.prototype,path);
  }
}
