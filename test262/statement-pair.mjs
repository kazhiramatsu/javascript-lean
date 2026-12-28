import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver, noFailure, sameChecks } from "./try-flow.mjs";
import { expectData } from "./annex-eval-common.mjs";

const cases = new Map([
  ["test/language/statementList/block-array-literal-with-item.js",{"sha256":"0890e362f122e408cdee79566e7172d49414c982408f4d6bb19c9a447c78560f","head":"block","last":"element","profile":"statementPair"}],
  ["test/language/statementList/block-array-literal.js",{"sha256":"378be35a04c3ffc1b50a762dc9f61246a750ded4ca0b2a9e705b2fd0aa2e21d7","head":"block","last":"empty","profile":"statementPair"}],
  ["test/language/statementList/block-arrow-function-assignment-expr.js",{"sha256":"7f8d685feecda71ec9fba92547d264ffcccd3e25f5e796ff452b3776f4956df9","head":"block","last":"expression","profile":"statementPair"}],
  ["test/language/statementList/block-arrow-function-functionbody.js",{"sha256":"3d3862252324541909da4178085ab99ac24e3df96d7202428a2959f7ac8020b3","head":"block","last":"body","profile":"statementPair"}],
  ["test/language/statementList/block-block-with-labels.js",{"sha256":"71d6d46e8a8e6eb182b3ec4f33cea94db575190f872343aef19a0aaa091e1439","head":"block","last":"labelled","profile":"statementPair"}],
  ["test/language/statementList/block-block.js",{"sha256":"5f1d771a7eec599b6d4f668c07df20c28c9778e8df5035ec611fa5e64dbd4480","head":"block","last":"block","profile":"statementPair"}],
  ["test/language/statementList/block-expr-arrow-function-boolean-literal.js",{"sha256":"231098ec78b5e50484fd05e2e3d8f093062dc892f0f5ececb3efadf6b7571171","head":"block","last":"comma","profile":"statementPair"}],
  ["test/language/statementList/block-let-declaration.js",{"sha256":"6e0ed3c51f364f25af62df0b63a87c2526f546906dbee0a2b22092b4c51b0964","head":"block","last":"bindings","profile":"statementPair"}],
  ["test/language/statementList/block-with-statment-array-literal-with-item.js",{"sha256":"dd1c75acfdb7929451de045d608535960ec5006c20210ef065c1ead0706c2e5e","head":"labelled","last":"element","profile":"statementPair"}],
  ["test/language/statementList/block-with-statment-array-literal.js",{"sha256":"8ab6dcab74797c0b38ec4c2624b98ffef199d1ccb0c9867b4db5fd8d9ac87beb","head":"labelled","last":"empty","profile":"statementPair"}],
  ["test/language/statementList/block-with-statment-arrow-function-assignment-expr.js",{"sha256":"caabb42a628cfd2f53ace925774a055895f55653e8531131ccded6a17be85e4a","head":"labelled","last":"expression","profile":"statementPair"}],
  ["test/language/statementList/block-with-statment-arrow-function-functionbody.js",{"sha256":"504b6a1fd6192ba6f07a50d0e367ea43df4656bafaf67ab1bf70a75dae94202f","head":"labelled","last":"body","profile":"statementPair"}],
  ["test/language/statementList/block-with-statment-block-with-labels.js",{"sha256":"b2f9cc4de2be4f4f4757aa9511432666c74ad98708303116097bdd74cb4247a3","head":"labelled","last":"labelled","profile":"statementPair"}],
  ["test/language/statementList/block-with-statment-block.js",{"sha256":"ff6735010b1857a09cec00e559ec5e3dd87939131adfcae8bb1ac015e1e73231","head":"labelled","last":"block","profile":"statementPair"}],
  ["test/language/statementList/block-with-statment-expr-arrow-function-boolean-literal.js",{"sha256":"ca0fe5e2d026b2a9cb141e0b15c2ff6af058424111e0e60dc01156d9e8e46c63","head":"labelled","last":"comma","profile":"statementPair"}],
  ["test/language/statementList/block-with-statment-let-declaration.js",{"sha256":"bd7e07608a15002a81a5c332ddfd3c3ea5aec009394c822bcda47ced156aa870","head":"labelled","last":"bindings","profile":"statementPair"}],
  ["test/language/statementList/class-array-literal-with-item.js",{"sha256":"f1ac0dabc068cfa7ad1b39bc2dd13420853ec6357ef301696df0859e407136fe","head":"cls","last":"element","profile":"statementPair"}],
  ["test/language/statementList/class-array-literal.js",{"sha256":"d7d9fccf67c5b22bf3e80e540531c2840747797b10fcff462051a40bd0859c5e","head":"cls","last":"empty","profile":"statementPair"}],
  ["test/language/statementList/class-arrow-function-assignment-expr.js",{"sha256":"d0f9a6b4281c03c2db67762a8c7e88aebb669b830f4eb141e83cdb12555319fc","head":"cls","last":"expression","profile":"statementPair"}],
  ["test/language/statementList/class-arrow-function-functionbody.js",{"sha256":"aa9fd1e48ff789c7c77adca9b191ed51f5df12c69788ad67120ace19371f60a2","head":"cls","last":"body","profile":"statementPair"}],
  ["test/language/statementList/class-block-with-labels.js",{"sha256":"683cada4996c619c2688a0a684fd9ae7e575455a475875cc494f8b0fa08a7de1","head":"cls","last":"labelled","profile":"statementPair"}],
  ["test/language/statementList/class-block.js",{"sha256":"5befb0ce7df719b820826a858235defa7df3996c06e700425df7d1e8572d03b8","head":"cls","last":"block","profile":"statementPair"}],
  ["test/language/statementList/class-expr-arrow-function-boolean-literal.js",{"sha256":"176b269601dc7ea85289a25fa3ece4f2531895a5dc9f2753ecdc7a3a8b7454e8","head":"cls","last":"comma","profile":"statementPair"}],
  ["test/language/statementList/class-let-declaration.js",{"sha256":"47034c362bb9d308488e87610cb9f38e5084c6346e74a33900fcbefbfb553050","head":"cls","last":"bindings","profile":"statementPair"}],
  ["test/language/statementList/fn-array-literal-with-item.js",{"sha256":"29e930a579cf7f0a8df565ccc8cc9aa942f467cf1496d2450c52bd54dacbc60d","head":"fn","last":"element","profile":"statementPair"}],
  ["test/language/statementList/fn-array-literal.js",{"sha256":"acb5ee41127f1049a544d9843cc48d5cae4e7f06bb1000f3a8a175b862b6a797","head":"fn","last":"empty","profile":"statementPair"}],
  ["test/language/statementList/fn-arrow-function-assignment-expr.js",{"sha256":"90b1ec3c8dfd070dfb559a6372cb1de7c52b0faab465ec743e447a10a76fe098","head":"fn","last":"expression","profile":"statementPair"}],
  ["test/language/statementList/fn-arrow-function-functionbody.js",{"sha256":"022e9466c1feb2ef9ff97bef11e64fdf4ff42c8fcd4566bc86fd90b5f375a3e7","head":"fn","last":"body","profile":"statementPair"}],
  ["test/language/statementList/fn-block-with-labels.js",{"sha256":"7004cfbffa5917fdd890c8ef3682e9026ab6c1dc0a4332f62f7e1002aa9ca4f0","head":"fn","last":"labelled","profile":"statementPair"}],
  ["test/language/statementList/fn-block.js",{"sha256":"c6d576522919b1ca375d672b3c69ef768cab6d40a636c169b63beb15ebe056c4","head":"fn","last":"block","profile":"statementPair"}],
  ["test/language/statementList/fn-expr-arrow-function-boolean-literal.js",{"sha256":"3539a17bdb01943702a0e5521073825ea003782c18a066c64c3d5729afb77cc8","head":"fn","last":"comma","profile":"statementPair"}],
  ["test/language/statementList/fn-let-declaration.js",{"sha256":"fb4602aa4f98207a2ce69c5f967995d74a0006f9721fa36d4070b0c468b878d5","head":"fn","last":"bindings","profile":"statementPair"}],
]);

// The snippets below contain no user input. They inspect lexical cells in
// the current realm after the original Script, including escaped closures.
function read(ctx,code) {
  return new Script(code,{filename:"statement-pair-readback.js"})
    .runInContext(ctx,{timeout:1000});
}

export function capturePair(ctx,path,mode,{head,last},direct) {
  const clean = noFailure(ctx,path);
  const arrayProto = ctx.Array.prototype;
  const fnProto = ctx.Function.prototype;
  const objectProto = ctx.Object.prototype;
  const missing = ctx.ReferenceError;
  function unbound(name) {
    assert.throws(() => read(ctx,name),err => Object.getPrototypeOf(err) === missing.prototype &&
      err.constructor === missing,path);
  }
  const locals = ["fn","C","a","b","c","result","expected"];
  for (const k of locals) assert.equal(k in ctx,false,path);
  function constructor(x,name,writable) {
    assert.equal(typeof x,"function",path);
    assert.equal(Object.getPrototypeOf(x),fnProto,path);
    expectData(path,x,"length",0,false,false,true);
    expectData(path,x,"name",name,false,false,true);
    expectData(path,x,"prototype",x.prototype,writable,false,false);
    assert.equal(Object.getPrototypeOf(x.prototype),objectProto,path);
    expectData(path,x.prototype,"constructor",x,true,false,true);
  }
  function globals() {
    const published = head === "fn" && (!direct || mode === "sloppy");
    if (published) {
      expectData(path,ctx,"fn",ctx.fn,true,true,direct);
      constructor(ctx.fn,"fn",true);
    } else {
      assert.equal("fn" in ctx,false,path);
      unbound("fn");
    }
    for (const k of ["C","a","b","c"]) assert.equal(k in ctx,false,path);
    if (head === "cls" && !direct) constructor(read(ctx,"C"),"C",false);
    else unbound("C");
    if (last === "bindings" && !direct) {
      const cells = read(ctx,"[a,b,c]");
      assert.equal(cells[0],undefined,path);
      assert.equal(cells[1],42,path);
      assert.equal(cells[2],undefined,path);
    } else for (const name of ["a","b","c"]) unbound(name);
  }
  function completion(value) {
    switch (last) {
      case "block":
        assert.equal(value,head === "labelled" ? 3000 :
          mode === "strict" && !direct ? "use strict" : undefined,path);
        break;
      case "bindings": case "comma": case "labelled":
        assert.equal(value,42,path);
        break;
      case "element": case "empty":
        assert.ok(Array.isArray(value),path);
        assert.equal(Object.getPrototypeOf(value),arrayProto,path);
        expectData(path,value,"length",Number(last === "element"),true,false,false);
        if (last === "element") expectData(path,value,"0",42,true,true,true);
        else assert.equal(Object.hasOwn(value,"0"),false,path);
        break;
      case "expression": case "body":
        assert.equal(typeof value,"function",path);
        assert.equal(Object.getPrototypeOf(value),fnProto,path);
        expectData(path,value,"name","",false,false,true);
        expectData(path,value,"length",0,false,false,true);
        assert.equal(Object.hasOwn(value,"prototype"),false,path);
        // Only the two authenticated, closed, constant functions reach this point.
        assert.equal(Reflect.apply(value,undefined,[]),42,path);
        break;
      default: assert.fail(path);
    }
  }
  return value => { clean(); globals(); completion(value); };
}

function install(ctx,row,mode,spec) {
  const inspect = capturePair(ctx,row.path,mode,spec,false);
  const finish = sameChecks(ctx,row.path,[]);
  return value => {
    finish();
    assert.equal("result" in ctx,false,row.path);
    assert.equal("expected" in ctx,false,row.path);
    inspect(value);
  };
}

export const statementPair = makeObserver(cases,install);
