import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { expectData } from "./annex-eval-common.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { pinned, select } from "./function-checked.mjs";


const cases = new Map([
  ["test/language/function-code/10.4.3-1-1-s.js",{"sha256":"5d07b268f9e741332bccae193c24d54d2f51fe07f27648743645c38d59393dda","profile":"thisCreatedSloppy","kind":1,"probes":2}],
  ["test/language/function-code/10.4.3-1-2-s.js",{"sha256":"afc375ee8ebefacfc7e937bbf55184f3acf6735a1a43538114963ddd2e267548","profile":"thisCreatedSloppy","kind":2,"probes":2}],
  ["test/language/function-code/10.4.3-1-21-s.js",{"sha256":"202b7768fa533cdfa991a86ca1ace1569886e6702bc081240240b041d27b9838","profile":"thisCreatedStrict","kind":21,"probes":2}],
  ["test/language/function-code/10.4.3-1-21gs.js",{"sha256":"c7735400730381b0ba7302c7011aae737159853f67517d278ef7de3a5a040294","profile":"thisCreatedStrict","kind":21,"probes":0}],
  ["test/language/function-code/10.4.3-1-22-s.js",{"sha256":"a493d5d3b3580446cd504cba2edd1204a4d6f1e2401150c9161f554dc62d39dc","profile":"thisCreatedSloppy","kind":22,"probes":2}],
  ["test/language/function-code/10.4.3-1-22gs.js",{"sha256":"90844b10dd2bf8487dea04107e65d299fa2525d9bb467c6fc6279fa5fa6d5577","profile":"thisCreatedSloppy","kind":22,"probes":0}],
  ["test/language/function-code/10.4.3-1-23-s.js",{"sha256":"d4c1a2d5ae58b0704262f731dd6f832125dbccd77f945364870e00ccbd5ad54f","profile":"thisCreatedStrict","kind":23,"probes":2}],
  ["test/language/function-code/10.4.3-1-23gs.js",{"sha256":"4028c06110fd259d1d6b09fa5ef55bb741130a4b7317a78d8c07b39e09c7e6e4","profile":"thisCreatedStrict","kind":23,"probes":0}],
  ["test/language/function-code/10.4.3-1-24-s.js",{"sha256":"3f63157e50390dd1ca8ccec6eb8e41e04297a02575f4024b36532a9774a08f3c","profile":"thisCreatedSloppy","kind":24,"probes":2}],
  ["test/language/function-code/10.4.3-1-24gs.js",{"sha256":"83315baa95b3c720090cc0bd28baf754246742377fa6975d67d6c3579cdec75c","profile":"thisCreatedSloppy","kind":24,"probes":0}],
  ["test/language/function-code/10.4.3-1-25-s.js",{"sha256":"56d18be74e2682b3e6287616b383160e02407511a94fafefefb617bdaf0688a4","profile":"thisCreatedStrict","kind":25,"probes":2}],
  ["test/language/function-code/10.4.3-1-25gs.js",{"sha256":"f0a60f4a8c7ee2f59842a05dd115b4c033915a8540bcf8b03c04a87069e32343","profile":"thisCreatedStrict","kind":25,"probes":0}],
  ["test/language/function-code/10.4.3-1-26-s.js",{"sha256":"87a111ff730202b6c99e60bb8f02e4fdc817a952f5b024caaefe873db790df6c","profile":"thisCreatedSloppy","kind":26,"probes":2}],
  ["test/language/function-code/10.4.3-1-26gs.js",{"sha256":"a166c9a45dc389d017db48f12916636af0546f490e13248ac7faea80d9f05163","profile":"thisCreatedSloppy","kind":26,"probes":0}],
  ["test/language/function-code/10.4.3-1-3-s.js",{"sha256":"8d207e5041dcdeb914828d7351107b4b86a02970049ba435674b376287453c6b","profile":"thisCreatedSloppy","kind":3,"probes":2}],
  ["test/language/function-code/10.4.3-1-4-s.js",{"sha256":"393af55985554aaea5dc97678c9bb8b208b0297fa8d5de8bb050222fa6251547","profile":"thisCreatedSloppy","kind":4,"probes":2}],
  ["test/language/function-code/10.4.3-1-5-s.js",{"sha256":"c20a934bb822ccd7919c81c2334196757dbc97c755b309b3d4f73a622bc2c237","profile":"thisCreated","kind":5,"probes":2}],
]);

const profiles = new Map([
  ["thisCreated",{flags:[],modes:["sloppy","strict"]}],
  ["thisCreatedStrict",{flags:["onlyStrict"],modes:["strict"]}],
  ["thisCreatedSloppy",{flags:["noStrict"],modes:["sloppy"]}]
]);
export const {verifyEval,requireSource} = pinned(cases,profiles);

function ordinary(path,ctx,name,fnProto,objectProto) {
  const f = ctx[name];
  assert.equal(typeof f,"function",path);
  expectData(path,ctx,name,f,true,true,false);
  assert.equal(Object.getPrototypeOf(f),fnProto,path);
  expectData(path,f,"name",name,false,false,true);
  expectData(path,f,"length",0,false,false,true);
  expectData(path,f,"prototype",f.prototype,true,false,false);
  assert.equal(Object.getPrototypeOf(f.prototype),objectProto,path);
  expectData(path,f.prototype,"constructor",f,true,false,true);
}

function monitor(ctx,row,mode,spec,source) {
  const {path} = row, n = spec.kind;
  requireSource(row,spec,source);
  const fn = ctx.Function.prototype, base = ctx.Object.prototype, root = ctx.globalThis;
  const clean = noFailure(ctx,path);
  const probes = literalProbes(ctx,path), negative = [];
  const names = ["foo","bar","foobar","f","obj"];
  for (const key of names) assert.equal(key in ctx,false,path);
  ctx.assert.notSameValue = new Proxy(ctx.assert.notSameValue,{
    apply(target,self,args) {
      negative.push([...args]);
      const result = Reflect.apply(target,self,args);
      assert.equal(result,undefined,path);
      return result;
    }
  });
  return result => {
    clean();
    assert.equal(result,undefined,path);
    const globals = n <= 5 ? names.slice(0,n === 5 ? 3 : 2) : [n < 25 ? "f" : "obj"];
    for (const key of names) assert.equal(Object.hasOwn(ctx,key),globals.includes(key),path);
    if (n <= 5) {
      for (const key of globals) ordinary(path,ctx,key,fn,base);
      assert.equal(negative.length,0,path);
      const label = ["","1",'"1"',"undefined","true","foobar"][n];
      probes.same(["","number","string","undefined","boolean","function"][n],"foo.call("+label+")");
      probes.same(n === 5 ? "function" : "object","bar.call("+(n === 3 ? "" : label)+")");
      probes.finish(spec.probes);
      return;
    }
    probes.finish(0);
    assert.equal(negative.length,spec.probes,path);
    const held = n >= 25;
    let prototype;
    if (held) {
      expectData(path,ctx,"obj",ctx.obj,true,true,false);
      assert.equal(typeof ctx.obj,"object",path);
      assert.notEqual(ctx.obj,root,path);
      assert.equal(Reflect.ownKeys(ctx.obj).length,0,path);
      prototype = Object.getPrototypeOf(ctx.obj);
      assert.equal(Object.getPrototypeOf(prototype),base,path);
      const f = prototype.constructor;
      expectData(path,prototype,"constructor",f,true,false,true);
      assert.equal(Object.getPrototypeOf(f),fn,path);
      expectData(path,f,"name","",false,false,true);
      expectData(path,f,"length",0,false,false,true);
      expectData(path,f,"prototype",prototype,true,false,false);
    } else {
      ordinary(path,ctx,"f",fn,base);
      prototype = ctx.f.prototype;
    }
    if (!spec.probes) return;
    const [one,two] = negative;
    assert.equal(one.length,3,path);
    assert.equal(typeof one[0],"object",path);
    assert.notEqual(one[0],root,path);
    assert.equal(Object.getPrototypeOf(one[0]),prototype,path);
    assert.equal(Reflect.ownKeys(one[0]).length,0,path);
    if (held) assert.equal(one[0],ctx.obj,path);
    assert.equal(one[1],root,path);
    assert.equal(one[2],held ? "obj" : "(new f())",path);
    assert.equal(two.length,3,path);
    assert.equal(two[0],"object",path);
    assert.equal(two[1],"undefined",path);
    assert.equal(two[2],held ? "(typeof obj)" : "typeof (new f())",path);
  };
}

export const thisCreated = makeObserver(select(cases,"thisCreated"),monitor);
export const thisCreatedStrict = makeObserver(select(cases,"thisCreatedStrict"),monitor);
export const thisCreatedSloppy = makeObserver(select(cases,"thisCreatedSloppy"),monitor);
