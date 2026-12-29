import assert from "node:assert/strict";
import { Script } from "node:vm";

const shape = /^test\/built-ins\/Temporal\/(Duration|Instant|PlainDate|PlainDateTime|PlainTime|PlainYearMonth|ZonedDateTime)\/prototype\/(add|subtract|with)\/argument-(invalid-property|mixed-sign|not-object|singular-properties)\.js$/;
const keys = ["days","hours","microseconds","milliseconds","minutes","months","nanoseconds","seconds","weeks","years"];
const units = ["year","month","week","day","hour","minute","second","millisecond","microsecond","nanosecond"];

export function durationRejectionSite(path) {
  const m = shape.exec(path);
  if (!m || (m[2] === "with" && m[1] !== "Duration")) return;
  return { family:m[1], op:m[2], kind:m[3] };
}

const realm = new Script("[TypeError,RangeError,Object.prototype,Array.prototype,Function.prototype]");
const binding = new Script("instance");
const read = (s,ctx) => s.runInContext(ctx,{timeout:1000});
const sym = Symbol(), arrow = Symbol();
const object = v => v !== null && (typeof v === "object" || typeof v === "function");

function inputs({family,op,kind}) {
  const update = op === "with";
  if (kind === "singular-properties") return units.map((k,i) => [{[k]:i+1}]);
  if (kind === "invalid-property")
    return [ {}, ...update ? [[],arrow] : [], {nonsense:true}, {sign:1} ].map(x => [x]);
  if (kind === "not-object")
    return [undefined,null,true,"",...update ? ["P1D","string"] : [],sym,7,7n,
      ...update ? [] : [[],arrow]].map(x => [x]);
  const mixed = family === "PlainYearMonth" ? {years:1,months:-3} : {hours:1,minutes:-30};
  return ["PlainDate","PlainDateTime","PlainYearMonth","ZonedDateTime"].includes(family)
    ? [[mixed,{overflow:"constrain"}],[mixed,{overflow:"reject"}]] : [[mixed]];
}

// The first execution is untouched. In a second fresh realm, pass a
// forwarding proxy for each object argument. Record all Get operations,
// including attempts to consult the overflow option before conversion.
export function observeDurationRejections(row,script,original,ctx) {
  const path = row.path, site = durationRejectionSite(path);
  const {family,op,kind} = site, rows = inputs(site);
  const [Type,Range,base,array,functionProto] = read(realm,ctx);
  const proto = ctx.Temporal[family].prototype;
  const receiver = read(binding,original);
  assert.equal(Object.getPrototypeOf(receiver),original.Temporal[family].prototype,path);
  const expected = ([x]) => kind === "mixed-sign" || (x === "" && op !== "with") ? Range : Type;
  const seen = new Set(), errors = new Set();
  let index = 0, current;
  function wrap(value,want,trace) {
    if (want === sym) {
      assert.equal(typeof value,"symbol",path);
      assert.equal(Symbol.keyFor(value),undefined,path);
      return value;
    }
    if (want !== arrow && !object(want)) {
      assert.equal(value,want,path);
      return value;
    }
    assert.ok(!seen.has(value),path);
    seen.add(value);
    if (want === arrow) {
      assert.equal(typeof value,"function",path);
      assert.equal(Object.getPrototypeOf(value),functionProto,path);
      assert.equal(value.name,"",path);
      assert.equal(value.length,0,path);
      assert.equal(Object.hasOwn(value,"prototype"),false,path);
    } else if (Array.isArray(want)) {
      assert.equal(Object.getPrototypeOf(value),array,path);
      assert.ok(Array.isArray(value) && value.length === 0,path);
    } else {
      assert.equal(Object.getPrototypeOf(value),base,path);
      assert.deepEqual(Reflect.ownKeys(value),Object.keys(want),path);
      for (const [k,v] of Object.entries(want)) {
        assert.deepEqual(Object.getOwnPropertyDescriptor(value,k),
          {value:v,writable:true,enumerable:true,configurable:true},path);
      }
    }
    return new Proxy(value,{get(target,key,receiver) {
      trace.push(key);
      return Reflect.get(target,key,receiver);
    }});
  }
  proto[op] = new Proxy(proto[op],{apply(fn,self,args) {
    assert.equal(index,errors.size,path);
    current ??= self;
    assert.equal(current,self,path);
    assert.equal(Object.getPrototypeOf(self),proto,path);
    const want = rows[index], reads = [], options = [];
    assert.equal(args.length,want.length,path);
    const values = args.map((v,i) => wrap(v,want[i],i ? options : reads));
    try {
      Reflect.apply(fn,self,values);
    } catch (err) {
      const C = expected(want);
      assert.equal(err.constructor,C,path);
      assert.equal(Object.getPrototypeOf(err),C.prototype,path);
      assert.ok(!errors.has(err),path);
      errors.add(err);
      assert.deepEqual(reads,object(args[0]) ? keys : [],path);
      assert.deepEqual(options,[],path);
      throw err;
    }
    assert.fail(path);
  }});
  ctx.assert.throws = new Proxy(ctx.assert.throws,{apply(fn,self,args) {
    assert.equal(args[0],expected(rows[index]),path);
    const result = Reflect.apply(fn,self,args);
    assert.equal(errors.size,++index,path);
    return result;
  }});
  script.runInContext(ctx,{timeout:2000});
  assert.equal(index,rows.length,path);
  assert.equal(read(binding,ctx),current,path);
  assert.equal(current.toString(),receiver.toString(),path);
}
