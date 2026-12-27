import assert from "node:assert/strict";
import { Script } from "node:vm";

const cases = new Map([
  ["test/language/statements/for-of/generator-close-via-break.js",{"sha256":"caec642835e2a869f0e46c4aa14185eeec0cf61a4749501a30881ea1aa52cdc3","kind":"generator-close-via-break"}],
  ["test/language/statements/for-of/generator-close-via-continue.js",{"sha256":"fd0b95eb5fee1fbfc1db35541dfb578c1dc4be863422c05dc1ff37d97076ad3a","kind":"generator-close-via-continue"}],
  ["test/language/statements/for-of/generator-close-via-return.js",{"sha256":"ffb8f55bd552dd583f7e58d798f6be23e3484333f3b548be330e1e76b085a7e6","kind":"generator-close-via-return"}],
  ["test/language/statements/for-of/generator-close-via-throw.js",{"sha256":"e8b00c28a5065ec0615a7be359cf9f9035a800bd19c5a4becea3821635849417","kind":"generator-close-via-throw"}],
  ["test/language/statements/for-of/generator-next-error.js",{"sha256":"9f0e18c13847ca3dcde57344666c13c2850687a6851dc502e4fc229a024c109f","kind":"generator-next-error"}],
  ["test/language/statements/for-of/iterator-close-non-object.js",{"sha256":"9a4cded3aaa35cca1d0a610ea58c8a7fa57558b5e50e23c2e9449110fb261cc0","kind":"iterator-close-non-object"}],
  ["test/language/statements/for-of/iterator-close-non-throw-get-method-abrupt.js",{"sha256":"9859de805ee114a3e0748fe6ac9de86493eddbc61d9644e657e83542aff514de","kind":"iterator-close-non-throw-get-method-abrupt"}],
  ["test/language/statements/for-of/iterator-close-non-throw-get-method-is-null.js",{"sha256":"6b2b4cb3b7a395d32bdc8e21bc5cac0ca671e78bc52caa372734df1be651ab23","kind":"iterator-close-non-throw-get-method-is-null"}],
  ["test/language/statements/for-of/iterator-close-non-throw-get-method-non-callable.js",{"sha256":"9c01ef5829dad31aa419b50cc16aa4e24f50e3411a2484b314b32117c113b9e7","kind":"iterator-close-non-throw-get-method-non-callable"}],
  ["test/language/statements/for-of/iterator-close-throw-get-method-abrupt.js",{"sha256":"770848caa62e596adcc1125cb0021e7dc864076ce8da37b218c89ddf9f00ca04","kind":"iterator-close-throw-get-method-abrupt"}],
  ["test/language/statements/for-of/iterator-close-throw-get-method-non-callable.js",{"sha256":"49c0a851d2a34ce55a9e2ca7c4690ec84f95368bf1424819481843e00858aa26","kind":"iterator-close-throw-get-method-non-callable"}],
  ["test/language/statements/for-of/iterator-close-via-break.js",{"sha256":"ccf819ec27f5a21e29f96a662747b8c0ffe7e07c103b7a021577be6c73d9b5ed","kind":"iterator-close-via-break"}],
  ["test/language/statements/for-of/iterator-close-via-continue.js",{"sha256":"3e8e8844d4476d7fe69a113cecbe02b415eb3352f3c03e065ae408850d6dfcc8","kind":"iterator-close-via-continue"}],
  ["test/language/statements/for-of/iterator-close-via-return.js",{"sha256":"cb055dce12831b09527194dae6cd175172c32f1a5d068de4cb2d0a63fd50ed49","kind":"iterator-close-via-return"}],
  ["test/language/statements/for-of/iterator-close-via-throw.js",{"sha256":"f4cabc1f013eb26473eaab3440e06e4e71a5ec5f8d80490d92db1546d426baa8","kind":"iterator-close-via-throw"}],
  ["test/language/statements/for-of/iterator-next-error.js",{"sha256":"4e8580375eb23d6b9de0b6ac45faeca2783fd01b5c154eb3dc34071c2097a4cf","kind":"iterator-next-error"}],
  ["test/language/statements/for-of/iterator-next-result-value-attr-error.js",{"sha256":"b1628dc14cbb851adb11eafbf44149810a8dcda8eafd0086a642e425ef8eb650","kind":"iterator-next-result-value-attr-error"}],
]);

export const observer = {
  paths: [...cases.keys()],
  get: path => cases.get(path),
  monitor: monitorForOfClose,
};

function inspect(ctx,src) {
  return new Script(src,{ filename:"for-of-inspection.js" }).runInContext(ctx,{ timeout:1000 });
}

function expectedChecks(kind) {
  const checks = [];
  const equal = (n,...notes) => checks.push(["sameValue",n,n,...notes]);
  const throws = name => checks.push(["throws",name]);
  const token = kind.match(/^(generator|iterator)-close-via-(break|continue|return|throw)$/);
  if (token) {
    const gen = token[1] === "generator";
    const label = gen ? "Generator" : "Iterator";
    if (gen) equal(0,"Generator is initialized in suspended state");
    equal(1,gen ? "Generator executes prior to first iteration" : "Value is retrieved");
    equal(0,gen ? "Generator is paused during first iteration" : "Iterator is not closed");
    equal(1,label+" does not restart following interruption");
    equal(1,"A single iteration occurs");
    equal(1,label+" is closed after `"+token[2]+"` statement");
  } else if (kind === "iterator-close-non-throw-get-method-is-null") {
    equal(1);
    equal(1);
  } else if (kind.includes("-next-")) {
    throws("Test262Error");
    equal(0,"The loop body is not evaluated");
    if (kind.startsWith("iterator-")) equal(0,"Iterator is not closed.");
  } else {
    throws(["iterator-close-non-object","iterator-close-non-throw-get-method-non-callable"]
      .includes(kind) ? "TypeError" : "Test262Error");
    equal(1,"The loop body is evaluated");
  }
  return checks;
}

function monitorForOfClose(ctx,row,mode,spec) {
  const { path } = row;
  assert.equal(spec,cases.get(path),path);
  assert.ok(mode === "sloppy" || mode === "strict",path);
  const { kind } = spec;
  const expected = expectedChecks(kind);
  const types = new Map(["TypeError","Test262Error"].map(name => [inspect(ctx,name),name]));
  const calls = [];
  for (const method of ["throws","sameValue"]) {
    ctx.assert[method] = new Proxy(ctx.assert[method],{
      apply(fn,receiver,args) {
        const result = Reflect.apply(fn,receiver,args);
        assert.equal(result,undefined,path);
        if (method === "throws") {
          assert.equal(args.length,2,path);
          assert.equal(typeof args[1],"function",path);
          assert.ok(types.has(args[0]),path);
          calls.push(["throws",types.get(args[0])]);
        } else calls.push(["sameValue",...args]);
        return result;
      }
    });
  }
  return result => {
    assert.equal(result,undefined,path);
    assert.deepEqual(calls,expected,path);
    const firstFailed = kind.includes("-next-");
    const generator = kind.startsWith("generator-");
    assert.equal(ctx.iterationCount,firstFailed ? 0 : 1,path);
    if (kind.includes("-close-via-")) {
      assert.equal(ctx.startedCount,1,path);
      assert.equal(ctx[generator ? "finallyCount" : "returnCount"],1,path);
      if (!generator && !kind.endsWith("-return")) assert.equal(ctx.x,null,path);
    }
    if (kind.endsWith("-is-null")) {
      assert.equal(ctx.returnGets,1,path);
      assert.equal(ctx._,1,path);
    }
    if (firstFailed && !generator) assert.equal(ctx.returnCount,0,path);
    if (generator) {
      const exhausted = inspect(ctx,
        "(() => {const x=iterable.next(); return x.done===true && x.value===undefined;})()");
      assert.equal(exhausted,true,path);
      if (!firstFailed) assert.equal(ctx.finallyCount,1,path);
    }
  };
}
