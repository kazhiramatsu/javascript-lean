import assert from "node:assert/strict";

// Observe only calls originating in the test. Nested calls inside
// propertyHelper.js, isConstructor.js or assert.throws do not count twice.
export function traceHarness(ctx) {
  let depth = 0;
  const events = [];
  function wrap(obj,name,label=name) {
    if (typeof obj[name] !== "function") return;
    obj[name] = new Proxy(obj[name],{
      apply(target,receiver,args) {
        if (depth) return Reflect.apply(target,receiver,args);
        ++depth;
        try {
          const event = {name:label,args};
          events.push(event);
          const result = Reflect.apply(target,receiver,args);
          event.result = result;
          return result;
        } finally { --depth; }
      },
    });
  }
  for (const name of ["sameValue","notSameValue","throws","compareArray"]) wrap(ctx.assert,name);
  for (const name of ["isConstructor","verifyProperty","assert"]) wrap(ctx,name);
  return (record,order) => {
    assert.equal(events.length,record.probes,record.kind);
    assert.deepEqual(events.map(e=>e.name),order,record.kind);
    for (const {name,result,args} of events) {
      if (name === "isConstructor") assert.equal(typeof result,"boolean");
      else if (name === "verifyProperty") assert.equal(result,true);
      else assert.equal(result,undefined,name);
      if (name === "assert") assert.equal(args[0],true);
      if (name === "sameValue") assert.ok(Object.is(args[0],args[1]));
      if (name === "notSameValue") assert.ok(!Object.is(args[0],args[1]));
    }
    return events;
  };
}
