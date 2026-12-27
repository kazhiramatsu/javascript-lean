import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { Script } from "node:vm";

const accepted = new Map([
  ["test/language/statements/async-function/cptn-decl.js","24fcdf381cea49595a8d161954d303718607e7160bf64deb78b546067a0c23d9"],
  ["test/language/statements/class/cptn-decl.js","7015f8441010b5feb72c5a6bf369500783a04a0dc1a6585edb82e3a419f9d7e0"],
  ["test/language/statements/const/cptn-value.js","eb73132a2020ec248079749891dd5b0940dcb3e442cc66f57c3650422f31b58c"],
  ["test/language/statements/empty/cptn-value.js","bc81e54969488d71d24e41054e780cc3b9ae5a9072d626253245ecf582866396"],
  ["test/language/statements/function/cptn-decl.js","ff0d259f3f660195c10959162e89a3f6b645b6d417fae63c53ddae32014cb7d5"],
  ["test/language/statements/generators/cptn-decl.js","6c839dd2d3636db554aa95971aee0fcd8893ccd1aa53e11a92b6b1f8e3f059f5"],
  ["test/language/statements/let/cptn-value.js","3fc487e463d52bae33bc089ceb8395d656cec56f443aa55904155a4b390d3c7d"],
  ["test/language/statements/variable/cptn-value.js","746f5fed7e3485833ffa3e17dd341c2f673c9e05e5518f7f3e0ee40588814496"],
]);

export const flatCompletionFor = path => accepted.has(path) ? "completionDeclarations" : undefined;

export function flatCompletionPlan(row, source) {
  const plan = flatCompletionMetadata(row);
  assert.equal(createHash("sha256").update(source).digest("hex"),row.sha256,row.path);
  return plan;
}

export function flatCompletionMetadata(row) {
  const { path } = row;
  const wanted = accepted.get(path);
  assert.ok(wanted,path);
  assert.equal(row.sha256,wanted,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.includes,row.modes,row.harness],
    ["positive",null,[],[],["sloppy","strict"],["assert.js","sta.js"]],path);
  return { kind:path.split("/")[3],strings:true };
}

function observe(ctx,expression) {
  return new Script(expression,{ filename:"declaration-observation.js" })
    .runInContext(ctx,{ timeout:1000 });
}

const declarations = [
  "Single declaration without initializer",
  "Single declaration bearing initializer",
  "Multiple declarations, final without initializer",
  "Multiple declarations, final bearing initializer"
];

export function monitorFlatCompletion(ctx, row, mode, plan) {
  const { path } = row;
  const { kind } = plan;
  assert.ok(accepted.has(path),path);
  const strict = mode === "strict";
  const factory = ["function","async-function","generators"].includes(kind);
  const vars = ["variable","let"].includes(kind);
  const expected = vars ? [undefined,undefined,undefined,undefined,7,9,11,14]
    : kind === "const" ? [undefined,undefined,4,6]
    : kind === "empty" ? [undefined,2,3] : [undefined,1];
  const notes = vars ? declarations : kind === "const" ? ["Single declaration","Multiple declarations"] : [];
  const names = Array.from({length:16}, (_,i) => "test262id"+(i+1));
  const table = new Map();
  const effects = [
    [[1,undefined]], [[2,2]], [[3,3],[4,undefined]], [[5,undefined],[6,6]],
    [[8,undefined]], [[10,10]], [[12,12],[13,undefined]], [[15,undefined],[16,16]]
  ];
  const events = [];
  for (const name of ["f","C",...names]) assert.equal(name in ctx,false,path);
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,receiver,args) {
      const e = {args,result:Reflect.apply(fn,receiver,args),f:ctx.f};
      if (kind === "variable" && !strict) {
        assert.ok(events.length < effects.length,path);
        for (const [index,value] of effects[events.length]) table.set(names[index-1],value);
      }
      for (const name of names) {
        assert.equal(Object.hasOwn(ctx,name),table.has(name),path);
        if (table.has(name)) assert.equal(ctx[name],table.get(name),path);
      }
      assert.equal(Object.hasOwn(ctx,"f"),factory && !strict,path);
      assert.equal(Object.hasOwn(ctx,"C"),false,path);
      events.push(e);
      return e.result;
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(events.length,expected.length,path);
    expected.forEach((value,i) => {
      const e = events[i];
      assert.equal(e.result,undefined,path);
      assert.equal(e.args.length,i < notes.length ? 3 : 2,path);
      assert.equal(e.args[0],value,path);
      assert.equal(e.args[1],value,path);
      if (i < notes.length) assert.equal(e.args[2],notes[i],path);
      if (factory && !strict) {
        assert.equal(typeof e.f,"function",path);
        assert.equal(e.f.name,"f",path);
      }
    });
    if (factory && !strict) {
      assert.notEqual(events[0].f,events[1].f,path);
      assert.equal(ctx.f,events[1].f,path);
    }
    const hidden = ["C",...names.filter(name => !table.has(name))];
    if (!factory || strict) hidden.push("f");
    assert.equal(observe(ctx,hidden.map(name => "typeof "+name+" === 'undefined'").join(" && ")),true,path);
  };
}
