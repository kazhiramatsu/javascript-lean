import assert from "node:assert/strict";
import { bindings, counters, instrument, makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/annexB/language/statements/try/catch-redeclared-for-in-var.js",{"sha256":"bc512511c248420659080d7f771eeb0678e31aa871afcb260802dc0c90900c05","kind":"keys","probes":3}],
  ["test/annexB/language/statements/try/catch-redeclared-for-of-var.js",{"sha256":"c91c908dcf3bd598486169bc3d254d5c1380a9bc17e1ea0ee4ebd0841e267893","kind":"values","probes":3}],
  ["test/annexB/language/statements/try/catch-redeclared-for-var.js",{"sha256":"3e04a153c3fc39162f32ceebacaa43a07d4b780ace8155cc0733a51150ea58db","kind":"counted","probes":3}],
  ["test/annexB/language/statements/try/catch-redeclared-var-statement-captured.js",{"sha256":"ad01ab0868cc69adf58392e9b08d10009a78d338c0e68fb45ca38e0a787e3a09","kind":"closure","probes":1}],
  ["test/annexB/language/statements/try/catch-redeclared-var-statement.js",{"sha256":"2052b18317dc967f811a202f89599d5dbfa7688e54e71bbc84aa1038caab0cef","kind":"plain","probes":1}],
]);


const loopSlots = ["before","during","after"];
const names = [...loopSlots,"err","foo","capturedFoo"];

function expected(kind) {
  if (kind === "closure" || kind === "plain") {
    return [["prior to throw","prior to throw"]];
  }
  const first = ["exception","exception"];
  if (kind === "counted") {
    return [first,["loop initializer","loop initializer"],["increment","increment"]];
  }
  const v = kind === "keys" ? "propertyName" : 2;
  return [first,[v,v,"during loop body evaluation"],[v,v,"after loop body evaluation"]];
}

export const observer = makeObserver(cases,(ctx,row,mode,spec,source) => {
  const {path} = row;
  const values = expected(spec.kind);
  assert.equal(values.length,spec.probes,path);
  bindings(ctx,path,names,new Map());
  const functionProto = ctx.Function.prototype;
  const clean = noFailure(ctx,path);
  const checked = sameChecks(ctx,path,values);
  const effects = new Map((values.length === 1 ? ["foo"] : loopSlots)
    .map((slot,i) => [slot,values[i][0]]));
  const final = new Map(effects);
  if (values.length > 1) final.set("err",undefined);
  return result => {
    clean();
    checked();
    assert.equal(result,undefined,path);
    if (spec.kind === "closure") {
      const f = ctx.capturedFoo;
      assert.equal(typeof f,"function",path);
      assert.equal(Object.getPrototypeOf(f),functionProto,path);
      assert.equal(f.name,"capturedFoo",path);
      assert.equal(f.length,0,path);
      final.set("capturedFoo",f);
    }
    bindings(ctx,path,names,final);
    // No writes to the global err and no second write to the global foo.
    instrument(row,mode,spec,source,other => {
      const events = ["set","get"].flatMap(op => [...effects].map(([key,v]) => [op,key,v]));
      const slots = values.length === 1 ? ["foo"] : [...loopSlots,"err"];
      const complete = counters(other,path,slots,events);
      return output => {
        assert.equal(output,undefined,path);
        complete();
      };
    });
  };
});
