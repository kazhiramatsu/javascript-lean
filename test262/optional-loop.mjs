import assert from "node:assert/strict";
import { Script } from "node:vm";

const cases = new Map([
  ["test/language/expressions/optional-chaining/iteration-statement-do.js",{"sha256":"5eb82bf4847fbdcafae76fbf822c1ac154b49fffc721ab6bc4b64248b518d29e","kind":"do","probes":1}],
  ["test/language/expressions/optional-chaining/iteration-statement-for-in.js",{"sha256":"30ad3187be0d08aaae819be4424a377f5323eb183f0b87f87e66c8ca3b64c451","kind":"in","probes":1}],
  ["test/language/expressions/optional-chaining/iteration-statement-for-of-type-error.js",{"sha256":"fb4c4edb4bb3403e1ffd0738ca15f2de572c4167c6a7cadd855a84ece995035d","kind":"of","probes":4}],
  ["test/language/expressions/optional-chaining/iteration-statement-for.js",{"sha256":"afd7a82ae9815f97a57f588676fdea7490e9b730af7c33069af5637ecb6f788a","kind":"for","probes":5}],
  ["test/language/expressions/optional-chaining/iteration-statement-while.js",{"sha256":"ebd6f8777fff1e0150ec97c92e80145037b7d9af02fc572f41e957ed8471e812","kind":"while","probes":1}],
]);

export const observer = {
  paths: [...cases.keys()],
  get: path => cases.get(path),
  monitor: monitorOptionalLoop,
};

function inspect(ctx,src) {
  return new Script(src,{ filename:"loop-inspection.js" }).runInContext(ctx,{ timeout:1000 });
}

function monitorOptionalLoop(ctx,row,mode,spec) {
  const {path} = row;
  assert.equal(spec,cases.get(path),path);
  assert.ok(mode === "sloppy" || mode === "strict",path);
  const {kind,probes} = spec;
  const expected = kind === "in" ? ["ab"] : kind === "for" ? [1,0,0,1,0] : [1];
  const typeError = inspect(ctx,"TypeError");
  let count = 0;
  for (const method of ["sameValue","throws"]) {
    ctx.assert[method] = new Proxy(ctx.assert[method],{
      apply(fn,receiver,args) {
        assert.ok(count < probes,path);
        assert.equal(args.length,2,path);
        if (kind === "of") {
          assert.equal(method,"throws",path);
          assert.equal(args[0],typeError,path);
          assert.equal(typeof args[1],"function",path);
        } else {
          assert.equal(method,"sameValue",path);
          assert.equal(args[0],expected[count],path);
          assert.equal(args[1],expected[count],path);
        }
        const result = Reflect.apply(fn,receiver,args);
        assert.equal(result,undefined,path);
        count++;
        return result;
      }
    });
  }
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(count,probes,path);
    if (kind === "for") {
      assert.equal(inspect(ctx,"count"),1,path);
      assert.equal(inspect(ctx,"count2"),0,path);
      assert.equal(inspect(ctx,"touched"),0,path);
      assert.equal(inspect(ctx,"typeof Object.getOwnPropertyDescriptor(obj3,'a').get"),"function",path);
    } else if (kind === "in") {
      assert.equal(inspect(ctx,"str"),"ab",path);
      assert.equal(inspect(ctx,"Object.keys(obj.inner).join('')"),"ab",path);
    } else if (kind === "of") {
      assert.equal(inspect(ctx,"obj"),undefined,path);
    } else {
      assert.equal(inspect(ctx,"count"),1,path);
    }
    for (const name of ["count","str","key","touched","count2","obj","obj2","obj3"]) {
      assert.equal(Object.hasOwn(ctx,name),false,path);
    }
  };
}
