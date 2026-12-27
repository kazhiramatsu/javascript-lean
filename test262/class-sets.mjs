// The original Script is executed without instrumentation. This independent
// run also tests every string, even on paths where the helper short-circuits.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";

const root = "test/built-ins/RegExp/unicodeSets/generated/";
const operands = ["character","character-class","character-class-escape","character-property-escape",
  "property-of-strings-escape","string-literal"];
const classes = new Map();
const property = name => name.includes("property");
for (const left of operands) for (const op of ["union","intersection","difference"]) {
  for (const right of operands) {
    classes.set(root + left + "-" + op + "-" + right + ".js",property(left) || property(right));
  }
}
assert.equal(classes.size,108);

export const classSetCase = path => classes.has(path);

export function validateClassSets(row) {
  const { path } = row;
  assert.ok(classes.has(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes],["positive",null,[],["sloppy","strict"]],path);
  assert.deepEqual(row.features,classes.get(path) ?
    ["regexp-unicode-property-escapes","regexp-v-flag"] : ["regexp-v-flag"],path);
  assert.deepEqual(row.includes,["regExpUtils.js"],path);
  assert.deepEqual(row.harness,["assert.js","sta.js","regExpUtils.js"],path);
}

export function observeClassSets(row,source,harness) {
  const { path } = row;
  validateClassSets(row);
  for (const mode of row.modes) {
    const ctx = scriptContext();
    for (const name of row.harness) {
      const text = harness.get(name);
      assert.equal(typeof text,"string",name);
      new Script(text,{filename:name}).runInContext(ctx,{timeout:1000});
    }
    const joins = [], tests = [];
    const test = ctx.RegExp.prototype.test;
    ctx.Array.prototype.join = new Proxy(ctx.Array.prototype.join,{
      apply(fn,self,args) {
        assert.equal(args.length,1,path);
        assert.equal(args[0],"",path);
        const result = Reflect.apply(fn,self,args);
        joins.push({ result, items:Array.from(self) });
        return result;
      },
    });
    ctx.RegExp.prototype.test = new Proxy(test,{
      apply(fn,self,args) {
        assert.equal(args.length,1,path);
        const result = Reflect.apply(fn,self,args);
        tests.push({ re:self, input:args[0], result });
        return result;
      },
    });
    const body = (mode === "strict" ? '"use strict";\n' : "") + source;
    assert.equal(new Script(body,{filename:path}).runInContext(ctx,{timeout:1000}),undefined,path);
    assert.equal(joins.length,2,path);
    assert.equal(tests.length,2,path);
    assert.equal(tests[0].re,tests[1].re,path);
    for (const [i,{ re,input,result }] of tests.entries()) {
      assert.equal(re.flags,"v",path);
      assert.equal(re.lastIndex,0,path);
      assert.equal(input,joins[i].result,path);
      assert.equal(result,i === 0 && joins[0].items.length !== 0,path);
      for (const item of joins[i].items) {
        assert.equal(typeof item,"string",path);
        assert.equal(Reflect.apply(test,re,[item]),i === 0,path);
      }
    }
  }
}
