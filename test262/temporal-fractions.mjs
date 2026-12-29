import assert from "node:assert/strict";
import { Script } from "node:vm";

const shape = /^test\/built-ins\/Temporal\/(Instant|PlainDate|PlainDateTime|PlainMonthDay|PlainTime|PlainYearMonth|ZonedDateTime)\/(compare|from|prototype\/(?:equals|since|until))\/no-fractional-minutes-hours\.js$/;

export function fractionSite(path) {
  const parts = shape.exec(path);
  if (!parts) return;
  const family = parts[1], op = parts[2].split("/").at(-1);
  if (family === "PlainMonthDay" && !["equals","from"].includes(op)) return;
  if (family === "PlainTime" && !["compare","from"].includes(op)) return;
  return {family,op};
}

const values = new Script("invalidStrings");
const instance = new Script("instance");
const range = new Script("RangeError");
const read = (getter,ctx) => getter.runInContext(ctx,{timeout:1000});

export function observeFractions(row,script,original,ctx) {
  const path = row.path, {family,op} = fractionSite(path);
  const date = family === "PlainTime" ? "" : "2025-04-03T";
  const zone = family === "Instant" ? "[UTC]" : "";
  const rows = [[date+"05:07.123"+zone,"Fractional minutes"],[date+"12.5"+zone,"Fractional hours"]];
  const check = realm => assert.deepEqual(
    Array.from(read(values,realm),pair => Array.from(pair)),rows,path);
  check(original);
  const Range = read(range,ctx), C = ctx.Temporal[family], P = C.prototype;
  const compare = op === "compare", member = !compare && op !== "from";
  const holder = member ? P : C;
  const seen = new Set(), errors = new Set();
  let claims = 0, calls = 0, receiver;
  holder[op] = new Proxy(holder[op],{apply(fn,self,args) {
    assert.equal(calls,claims,path);
    const index = compare ? calls % 2 : 0, next = compare ? Math.floor(calls / 2) : calls;
    calls++;
    assert.equal(args.length,compare ? 2 : 1,path);
    assert.equal(args[index],rows[next][0],path);
    if (member) {
      receiver ??= self;
      assert.equal(self,receiver,path);
      assert.equal(Object.getPrototypeOf(receiver),P,path);
    } else assert.equal(self,C,path);
    if (compare) {
      const other = args[1-index];
      assert.equal(Object.getPrototypeOf(other),P,path);
      assert.ok(!seen.has(other),path);
      seen.add(other);
    }
    try {
      Reflect.apply(fn,self,args);
    } catch (error) {
      assert.equal(error.constructor,Range,path);
      assert.equal(Object.getPrototypeOf(error),Range.prototype,path);
      assert.ok(!errors.has(error),path);
      errors.add(error);
      throw error;
    }
    assert.fail(path);
  }});
  ctx.assert.throws = new Proxy(ctx.assert.throws,{apply(fn,self,args) {
    assert.equal(args[0],Range,path);
    const result = Reflect.apply(fn,self,args);
    assert.equal(errors.size,++claims,path);
    assert.equal(calls,claims,path);
    return result;
  }});
  script.runInContext(ctx,{timeout:2000});
  assert.equal(claims,rows.length*(compare ? 2 : 1),path);
  check(ctx);
  if (member) assert.equal(read(instance,ctx),receiver,path);
}
