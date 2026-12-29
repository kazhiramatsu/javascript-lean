// The original Script runs unmodified first. An independent run checks
// argument identity, fresh results and the order of optional property reads.
import assert from "node:assert/strict";
import { Script } from "node:vm";

const shape = /^test\/built-ins\/Temporal\/(PlainDate|PlainDateTime|PlainMonthDay|PlainTime|PlainYearMonth|ZonedDateTime)\/(from|prototype\/(?:with|add|subtract))\/(options|overflow)-undefined\.js$/;
const realm = new Script("({Temporal,RangeError})");
const timeout = {timeout:1000};

function identify(path) {
  const [,type,slot,group] = shape.exec(path) ?? [];
  if (!type) return;
  const method = slot.split("/").at(-1);
  const factory = method === "from";
  const arithmetic = method === "add" || method === "subtract";
  const zoned = type === "ZonedDateTime";
  const object = group === "overflow";
  if (factory && (object || zoned)) return;
  if (arithmetic && (["PlainTime","PlainMonthDay"].includes(type) ||
      (!object && type === "PlainYearMonth"))) return;
  const helper = object ? !zoned : (factory && type === "PlainMonthDay") ||
    (!factory && type === "PlainTime");
  const profile = helper ? "temporalDefaultHelper" : "temporalDefault";
  return {profile,factory,method,type,object,arithmetic,zoned};
}

export const defaultProfile = path => identify(path)?.profile;

export function validateDefaults(row,profile) {
  const {path} = row;
  const info = identify(path);
  assert.equal(info?.profile,profile,path);
  const features = info.zoned && !info.object ? ["BigInt","Temporal"] : ["Temporal"];
  assert.deepEqual(row.features,features,path);
}

function form(args,path) {
  if (args.length === 1) return "omitted";
  assert.equal(args.length,2,path);
  const options = args[1];
  if (options === undefined) return "undefined";
  if (typeof options === "function") return "arrow";
  const names = Reflect.ownKeys(options);
  if (!names.length) return "empty";
  assert.deepEqual(names,["overflow"],path);
  assert.equal(options.overflow,undefined,path);
  return "property";
}

export function observeDefaults(row,script,ctx) {
  const {path} = row;
  const {factory,method,type,object,arithmetic,zoned} = identify(path);
  const {Temporal:T,RangeError:Range} = realm.runInContext(ctx,timeout);
  const ctor = T[type], proto = ctor.prototype;
  const holder = factory ? ctor : proto;
  const original = holder[method];
  const seen = new Set(), results = new Set(), forms = [];
  const literal = object && method === "with";
  let receiver, first;
  holder[method] = new Proxy(original,{
    apply(fn,self,args) {
      if (!forms.length) {
        first = args[0];
        receiver = self;
      }
      assert.equal(self,receiver,path);
      if (factory) assert.equal(self,ctor,path);
      else assert.equal(Object.getPrototypeOf(self),proto,path);
      assert.equal(seen.has(args[0]),!literal && forms.length > 0,path);
      seen.add(args[0]);
      forms.push(form(args,path));
      const out = Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(out),proto,path);
      assert.notEqual(out,self,path);
      assert.notEqual(out,args[0],path);
      assert.ok(!results.has(out),path);
      results.add(out);
      return out;
    },
  });
  script.runInContext(ctx,timeout);
  const expected = object ? ["property","empty","arrow"] :
    ["undefined","omitted",...(factory && type === "PlainDate" ? ["empty"] : []),"arrow"];
  assert.deepEqual(forms,expected,path);
  assert.equal(seen.size,literal ? forms.length : 1,path);

  // Change one policy on the original argument. A callable options
  // object provides properties and must never be invoked as a callback.
  const read = [];
  const options = new Proxy(()=>assert.fail(path),{
    get(target,k,self) {
      read.push(k);
      return k === "overflow" ? "constrain" : Reflect.get(target,k,self);
    },
  });
  const run = options => Reflect.apply(original,receiver,[first,options]);
  const baseline = run(options);
  assert.deepEqual(read,zoned && !arithmetic ? ["disambiguation","offset","overflow"] : ["overflow"],path);
  for (const out of results) assert.equal(Reflect.apply(proto.equals,out,[baseline]),true,path);
  if (arithmetic && type === "PlainYearMonth")
    assert.equal(Reflect.apply(proto.equals,baseline,[run({overflow:"reject"})]),true,path);
  else assert.throws(()=>run({overflow:"reject"}),Range,path);
}
