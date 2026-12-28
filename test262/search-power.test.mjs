import assert from "node:assert/strict";
import { test } from "node:test";
import { createContext, Script } from "node:vm";
import { requirePower, searchPowers } from "./search-power.mjs";

test("array search call lists distinguish computed keys and expected values", () => {
  const base = "test/built-ins/Array/prototype/";
  assert.equal(searchPowers(base+"indexOf/15.4.4.14-3-7.js"),"[.length 5]");
  assert.equal(searchPowers(base+"indexOf/15.4.4.14-5-12.js"),"[.index 2]");
  assert.equal(searchPowers(base+"lastIndexOf/15.4.4.15-5-12.js"),"[.index 2,.expected 2]");
  assert.equal(searchPowers(base+"lastIndexOf/15.4.4.15-5-12.js.other"),"[]");
});

test("an exact host power is checked per execution realm", () => {
  const a = createContext({}), b = createContext({});
  new Script("Math.pow = () => 4294967295").runInContext(a);
  assert.throws(() => requirePower(a,"inexact"),assert.AssertionError);
  requirePower(b,"fresh");
});
