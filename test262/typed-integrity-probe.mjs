export function sampleIntegrity() {
  "use strict";
  const rows = [];
  function snapshot(a) {
    return {
      extensible:Object.isExtensible(a),
      sealed:Object.isSealed(a),
      frozen:Object.isFrozen(a),
      attached:!a.buffer.detached,
      count:Reflect.ownKeys(a).length,
      first:Object.getOwnPropertyDescriptor(a,"0") ?? null,
      extra:Object.getOwnPropertyDescriptor(a,"b") ?? null,
    };
  }
  function execute(f,a) {
    try { return f(a) === a ? "receiver" : "other"; }
    catch (error) { return [error.constructor.name,error.message]; }
  }
  class Gone extends Int32Array {
    constructor(n) {
      super(n);
      this.buffer.transfer();
    }
  }
  for (const length of [0,1,2,10,1024]) {
    for (const detached of [false,true]) {
      for (const extra of detached || length > 2 ? [false] : [false,true]) {
        for (const method of ["preventExtensions","seal","freeze"]) {
          const a = detached ? new Gone(length) : new Int32Array(length);
          if (extra) a.b = "property";
          const before = snapshot(a);
          const outcome = execute(Object[method],a);
          const after = snapshot(a);
          const strictSet = execute(x => { x.c = 15; return x; },a);
          const define = extra && method === "preventExtensions" ?
            execute(x => Object.defineProperty(x,"b",length === 0
              ? {configurable:false,writable:false} : {configurable:false}),a) : null;
          rows.push({length,detached,extra,method,before,outcome,after,strictSet,define,final:snapshot(a)});
        }
      }
    }
  }
  return rows;
}
