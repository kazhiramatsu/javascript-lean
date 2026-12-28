import { Script } from "node:vm";
import assert from "node:assert/strict";
import { bindings, counters, instrument, makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/return/12.9-1.js",{"sha256":"f1aa1f658a03850fe785f1085cbd62fd281163d10f84c786fe2b549a2a35dfa7","kind":"sum","probes":1}],
  ["test/language/statements/return/S12.9_A3.js",{"sha256":"4d30009a3e1ad93636eebfdb49e787973c735186fece008b4a73afa65d0f27ae","kind":"simple","probes":0}],
  ["test/language/statements/return/S12.9_A5.js",{"sha256":"c6a385621a877dd8a655367c17affa1f3aad38b57f46542d29a3a9f3183b1b34","kind":"counters","probes":0}],
  ["test/language/statements/return/line-terminators.js",{"sha256":"fdef09dcd8ad13a7ae6b1c179594b89988e0481b627166400e5344e875a4eb52","kind":"lines","probes":4}],
]);

const ids = ["sum","innerTest","i","__evaluated","myfunc1","myfunc2","myfunc3","x1","x2","x3"];

function operands(kind) {
  if (kind === "sum") return [[15,15,"sum"]];
  if (kind === "lines") return ["000A","000D","2028","2029"].map(code =>
    [undefined,undefined,"#1: LineTerminator(U-"+code+
      ") between return and Identifier_opt yields return without Identifier_opt"]);
  return [];
}

function expected(ctx,path,kind) {
  if (kind === "sum") return new Map([["sum",15]]);
  if (kind === "simple") return new Map([["__evaluated",undefined]]);
  const globals = new Map();
  if (kind === "counters") {
    for (let n=1;n<=3;n++) {
      const name = "myfunc"+n;
      const fn = ctx[name];
      assert.equal(typeof fn,"function",path);
      assert.equal(fn.name,name,path);
      assert.equal(fn.length,0,path);
      globals.set(name,fn);
      globals.set("x"+n,2);
    }
  }
  return globals;
}

function counterEvents() {
  const events = [];
  for (let n=1;n<=3;n++) {
    const key = "x"+n;
    events.push(["set",key,1],["get",key,1],["set",key,2]);
    if (n === 2) events.push(["get",key,2]); // return x2
    if (n !== 3) events.push(["get",key,2]); // guard
  }
  for (let n=1;n<=3;n++) {
    const key = "x"+n;
    events.push(["get",key,2],["set",key,3]);
    if (n === 2) events.push(["get",key,3]);
  }
  return events;
}

function sumEvents() {
  const events = [["set","sum",0]];
  let total = 0;
  for (let j=1;j<6;j++) {
    events.push(["get","sum",total],["set","sum",total+j]);
    total += j;
  }
  events.push(["get","sum",total]);
  return events;
}

export const observer = makeObserver(cases,(ctx,row,mode,spec,source) => {
  const {path} = row;
  const {kind} = spec;
  const clean = noFailure(ctx,path);
  const checks = operands(kind);
  assert.equal(checks.length,spec.probes,path);
  const verify = sameChecks(ctx,path,checks);
  return value => {
    assert.equal(value,undefined,path);
    clean();
    verify();
    bindings(ctx,path,ids,expected(ctx,path,kind));
    if (kind === "counters" || kind === "sum") {
      instrument(row,mode,spec,source,other => {
        const observe = kind === "sum"
          ? counters(other,path,["sum"],sumEvents())
          : counters(other,path,["x1","x2","x3"],counterEvents());
        return result => {
          assert.equal(result,undefined,path);
          if (kind === "counters") {
            for (let j=1;j<=3;j++) {
              const out = new Script("myfunc"+j+"()").runInContext(other,{timeout:1000});
              assert.equal(out,j === 2 ? 3 : undefined,path);
            }
          }
          observe();
        };
      });
    }
  };
});
