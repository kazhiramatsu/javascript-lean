import assert from "node:assert/strict";
import { bindings, counters, instrument, makeObserver, noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/break/S12.8_A3.js",{"sha256":"0f884302f07cc2e17360e9fd717623294e3f66ca3d5888f3a9c362838adaf46b","kind":"global"}],
  ["test/language/statements/break/S12.8_A4_T1.js",{"sha256":"952c3c97212fecc0cf7ea306576209c98ea2da21ee4cb3e551846f0695764614","kind":"simple"}],
  ["test/language/statements/break/S12.8_A4_T2.js",{"sha256":"0827cd8feb2f84a6577c2b9de1efe16ee2e71ef0b80014dce084b004f3ae80c0","kind":"inner"}],
  ["test/language/statements/break/S12.8_A4_T3.js",{"sha256":"71a8bdb102a89ec4dffddeaee746b194d67876602ae42fe2dec908a04e7ba1e5","kind":"outer"}],
]);

const possible = ["x","y","xx","yy","IN_DO_FUNC","OUT_FUNC"];

function numeric(kind) {
  const scopes = new Map([["x",kind === "global" ? 2 : 1],["y",kind === "inner" ? 1 : 0]]);
  if (kind === "inner" || kind === "outer") {
    scopes.set("xx",1);
    scopes.set("yy",0);
  }
  return scopes;
}

function log(kind,data) {
  const events = Array.from(data.keys(),k => ["set",k,0]);
  if (kind === "global") {
    events.push(["set","x",2]);
  } else {
    events.push(["get","x",0],["set","x",1],["get","x",1]);
    if (data.has("xx")) events.push(["get","xx",0],["set","xx",1],["get","xx",1]);
    if (kind === "inner") events.push(["get","y",0],["set","y",1]);
  }
  // A correct first comparison short-circuits the rest of the final guard.
  events.push(["get","x",data.get("x")]);
  return events;
}

function functions(ctx,path,mode,kind) {
  const expected = new Map();
  if (kind === "global") {
    const fn = ctx.OUT_FUNC;
    assert.equal(typeof fn,"function",path);
    assert.equal(fn.name,"OUT_FUNC",path);
    assert.equal(fn.length,0,path);
    expected.set("OUT_FUNC",fn);
    // B.3.2.2 instantiates a global var. The abrupt transfer skips publication.
    if (mode === "sloppy") expected.set("IN_DO_FUNC",undefined);
  }
  return expected;
}

export const observer = makeObserver(cases,(ctx,row,mode,spec,source) => {
  const {path} = row;
  const clean = noFailure(ctx,path);
  const data = numeric(spec.kind);
  return value => {
    assert.equal(value,undefined,path);
    clean();
    const fns = functions(ctx,path,mode,spec.kind);
    bindings(ctx,path,possible,new Map([...data,...fns]));
    instrument(row,mode,spec,source,other => {
      const complete = counters(other,path,data.keys(),log(spec.kind,data));
      return result => {
        assert.equal(result,undefined,path);
        complete();
        const globals = functions(other,path,mode,spec.kind);
        bindings(other,path,["IN_DO_FUNC","OUT_FUNC"],globals);
      };
    });
  };
});
