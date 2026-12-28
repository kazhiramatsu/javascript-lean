// Run the untouched source in its own realm first. In the instrumented
// realm match each attempted call to both loop indices and require a read
// of overflow before a fresh native RangeError can satisfy the assertion.
import assert from "node:assert/strict";
import { Script } from "node:vm";

const shape = /^test\/built-ins\/Temporal\/(PlainDate|PlainDateTime|PlainMonthDay|PlainTime|PlainYearMonth|ZonedDateTime)\/(from|prototype\/(?:with|add|subtract))\/overflow-invalid-string\.js$/;
const realm = new Script("({Temporal,RangeError,Object})");
const bad = new Script("badOverflows");
const items = new Script("typeof validItems === 'undefined' ? validValues : validItems");
const timeout = {timeout:1000};

export function overflowPath(path) {
  const [,type,slot] = shape.exec(path) ?? [];
  if (!type) return false;
  return !["PlainMonthDay","PlainTime"].includes(type) || ["from","prototype/with"].includes(slot);
}

export function observeOverflow(row,script,ctx) {
  const {path} = row;
  const [,type,slot] = shape.exec(path);
  const method = slot.split("/").at(-1);
  const factory = method === "from", fresh = method === "with" ||
    (type === "PlainDateTime" && method === "add");
  const {Temporal:T,RangeError:Range,Object:Obj} = realm.runInContext(ctx,timeout);
  const ctor = T[type], holder = factory ? ctor : ctor.prototype;
  const order = type === "ZonedDateTime" && (factory || method === "with") ?
    ["disambiguation","offset","overflow"] : ["overflow"];
  const native = holder[method], records = [], seen = new Set(), errors = new Set();
  let receiver;
  holder[method] = new Proxy(native,{
    apply(fn,self,args) {
      if (!records.length) receiver = self;
      assert.equal(self,receiver,path);
      if (factory) assert.equal(self,ctor,path);
      else assert.equal(Object.getPrototypeOf(self),ctor.prototype,path);
      assert.equal(args.length,2,path);
      const [value,options] = args;
      assert.equal(Object.getPrototypeOf(options),Obj.prototype,path);
      assert.deepEqual(Reflect.ownKeys(options),["overflow"],path);
      assert.ok(!seen.has(options),path);
      seen.add(options);
      const option = Object.getOwnPropertyDescriptor(options,"overflow").value;
      assert.equal(typeof option,"string",path);
      const reads = [];
      const proxy = new Proxy(options,{
        get(target,k,receiver) {
          reads.push(k);
          return Reflect.get(target,k,receiver);
        },
      });
      try {
        Reflect.apply(fn,self,[value,proxy]);
      } catch (e) {
        assert.deepEqual(reads,order,path);
        assert.equal(Object.getPrototypeOf(e),Range.prototype,path);
        assert.ok(!errors.has(e),path);
        errors.add(e);
        records.push({value,option});
        throw e;
      }
      assert.fail(path);
    },
  });
  script.runInContext(ctx,timeout);
  const options = bad.runInContext(ctx,timeout);
  assert.ok(options.length && records.length,path);
  const values = factory ? items.runInContext(ctx,timeout) : [records[0].value];
  assert.equal(records.length,values.length * options.length,path);
  const literals = new Set();
  for (const [i,{value,option}] of records.entries()) {
    if (fresh) {
      assert.equal(Object.getPrototypeOf(value),Obj.prototype,path);
      assert.ok(!literals.has(value),path);
      literals.add(value);
    } else assert.equal(value,values[Math.floor(i/options.length)],path);
    assert.equal(option,options[i%options.length],path);
  }
  // An earlier RangeError must not mask a failure to reach the read.
  for (const value of values) {
    const stop = Object.freeze({});
    assert.throws(() => Reflect.apply(native,receiver,[value,{
      get overflow() { throw stop; },
    }]),error => error === stop,path);
  }
}
