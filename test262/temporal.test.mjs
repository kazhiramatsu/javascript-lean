import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import test from "node:test";
import { observeTemporal, temporalMetadata, temporalNode } from "./temporal.mjs";
import { signatures } from "./temporal-api.mjs";

test("signature extraction separates required arguments, optional parameters and accessors", () => {
  const heading = (section,s) => '<h1><span class="secnum">'+section+'</span> '+s+'</h1>';
  const reference = heading("1.2.1","Temporal.Instant ( . . . )");
  const from = heading("8.2.1","Temporal.Instant.from ( <var>arg</var> [ , <var>opt</var> ] )");
  const opt = heading("8.3.1","Temporal.Instant.prototype.toString ( [ <var>opt</var> ] )");
  const getter = heading("8.3.2","get Temporal.Instant.prototype.epochMilliseconds");
  const ctor = heading("8.1.1","Temporal.Instant ( <var>n</var> )");
  const row = signatures(reference+from+opt+getter+ctor).get("Instant");
  assert.deepEqual(row.methods,new Map([["static 1",["from"]],["instance 0",["toString"]]]));
  assert.deepEqual(row.getters,["epochMilliseconds"]);
  assert.equal(row.ctor,1);
  assert.throws(() => signatures(from+from));
  assert.throws(() => signatures(heading("8.1.2","Temporal.Unknown.from ( )")));
});

const harness = new Map([["assert.js",""],["sta.js",""],["propertyHelper.js",""]]);
function example() {
  const source = `const target = Temporal.Duration.compare;
    if (!Object.hasOwn(target, "length") || target.length !== 2) throw new Error("missing length");
    if (!Reflect.deleteProperty(target, "length")) throw new Error("not configurable");`;
  const row = { path:"test/built-ins/Temporal/Duration/compare/isolation.js",
    phase:"positive",type:null,flags:[],modes:["sloppy","strict"],features:["Temporal"],
    harness:[...harness.keys()],includes:["propertyHelper.js"],
    sha256:createHash("sha256").update(source).digest("hex") };
  return { row,source,profile:"temporalProperty" };
}

test("getter inspection does not assume propertyHelper.js is installed", () => {
  const { row } = example();
  assert.throws(() => temporalMetadata(row,"temporalGetter"));
  temporalMetadata({ ...row, includes:[], harness:["assert.js","sta.js"] },"temporalGetter");
});

test("a property deleted in one Temporal realm is present again in the next",
    { skip: !process.env.TEST262_TEMPORAL_NODE }, () => {
  const item = example();
  assert.deepEqual(observeTemporal([item],harness),
    { node:temporalNode,files:1,observations:2 });
  assert.throws(() => observeTemporal([item,item],harness));
  assert.throws(() => observeTemporal([{ ...item, source:item.source+" " }],harness));
  assert.throws(() => observeTemporal([item],new Map()));
});
