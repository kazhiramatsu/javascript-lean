import assert from "node:assert/strict";
import { Script } from "node:vm";

const cases = new Map([
  ["test/language/statements/for/12.6.3_2-3-a-ii-1.js",{"sha256":"ba93ea2f42a1a9c6014366f9876cfef1c73eb10f566428fb689cde4f83a679f1","kind":"literal","counter":false,"probes":1}],
  ["test/language/statements/for/12.6.3_2-3-a-ii-10.js",{"sha256":"0d9d0485a334ad30aaa4594de19cd86537ffeb9638dd76d0aab6085a2a392fb4","kind":"text1","counter":false,"probes":1}],
  ["test/language/statements/for/12.6.3_2-3-a-ii-11.js",{"sha256":"adfe4f0a82ba6e3ecaa48a208954c5e6228c1cc858ec8b2516e944503231d08e","kind":"undefined","counter":true,"probes":1}],
  ["test/language/statements/for/12.6.3_2-3-a-ii-12.js",{"sha256":"069bcf1b1c570927d4fb4a6967785e5de4b93cb3aaaac18500db86cc0c3e5954","kind":"null","counter":true,"probes":1}],
  ["test/language/statements/for/12.6.3_2-3-a-ii-13.js",{"sha256":"05b18c1d2bd1f14056fa78705835ce3d4d807b07df09acd463b3163e811ff43c","kind":"false","counter":true,"probes":1}],
  ["test/language/statements/for/12.6.3_2-3-a-ii-14.js",{"sha256":"6ffe47160a04e6c6204a0c16ac529ea25aa34f121443084460e65258bac6fb2a","kind":"nan","counter":true,"probes":1}],
  ["test/language/statements/for/12.6.3_2-3-a-ii-15.js",{"sha256":"b2d517489c0cd7b27c4e3bb964dd72c764f90926f766ce9b3230de30521881b2","kind":"positiveZero","counter":true,"probes":1}],
  ["test/language/statements/for/12.6.3_2-3-a-ii-16.js",{"sha256":"678c856b2b4c9c8676069c466a0e4a4b27f52817490a3ddeefe4b5818a0b053f","kind":"negativeZero","counter":true,"probes":1}],
  ["test/language/statements/for/12.6.3_2-3-a-ii-17.js",{"sha256":"e4654460094b055f8448096d7daf3f13f8b45a5182d089a6f325d82f0bd49e05","kind":"positive","counter":false,"probes":1}],
  ["test/language/statements/for/12.6.3_2-3-a-ii-18.js",{"sha256":"0c4bed82d3001884c152aabcaf7c17b1581780fb02eaca9bbe751133c5cbce8c","kind":"empty","counter":true,"probes":1}],
  ["test/language/statements/for/12.6.3_2-3-a-ii-19.js",{"sha256":"749ef474fad73c6067001e27522c303083e8214e552099e353d2782557de2da5","kind":"undefinedText","counter":false,"probes":1}],
  ["test/language/statements/for/12.6.3_2-3-a-ii-2.js",{"sha256":"3c1b720bfcbade64a1a4290753f4874a18c73dd947c1fc4e33615b8ca843ce30","kind":"boolean","counter":false,"probes":1}],
  ["test/language/statements/for/12.6.3_2-3-a-ii-20.js",{"sha256":"011e9e27a5e7e101653ce02c5fa204cc91eca214663fa4487c98d842e3d92b4b","kind":"nullText","counter":false,"probes":1}],
  ["test/language/statements/for/12.6.3_2-3-a-ii-21.js",{"sha256":"a0195568243b82a3cb3c97e4e6f8223ffad1507760800acc9ed64db4669b0d74","kind":"oneText","counter":false,"probes":1}],
  ["test/language/statements/for/12.6.3_2-3-a-ii-3.js",{"sha256":"cde0b7aa0504b6218f1e95c7166b1e2ba209b9dbd965bf4f463a0c9510953040","kind":"numberNan","counter":false,"probes":1}],
  ["test/language/statements/for/12.6.3_2-3-a-ii-4.js",{"sha256":"282d0aac017ae0983f48ce56a1e1c2e6fa0bbc8d87dfd27a243b6f5d226a2bf4","kind":"numberPositiveZero","counter":false,"probes":1}],
  ["test/language/statements/for/12.6.3_2-3-a-ii-5.js",{"sha256":"732e13256f1dda9438179b6712c633d1037405969f53b284e1041090bda66a14","kind":"numberNegativeZero","counter":false,"probes":1}],
  ["test/language/statements/for/12.6.3_2-3-a-ii-6.js",{"sha256":"5d0db43884ff0e127c5cff2e6afe4a1f7a2de5d012ab07a33df947f8940f332c","kind":"number12","counter":false,"probes":1}],
  ["test/language/statements/for/12.6.3_2-3-a-ii-7.js",{"sha256":"82a612bd6be38cce6ae0cf8afb4c9d278d4e8ac228566cc47c0646dc77f10cdf","kind":"textEmpty","counter":false,"probes":1}],
  ["test/language/statements/for/12.6.3_2-3-a-ii-8.js",{"sha256":"82a494dd9004cb025152502cc47a770e72080f33a2bcbfd26abfe43031053617","kind":"textUndefined","counter":false,"probes":1}],
  ["test/language/statements/for/12.6.3_2-3-a-ii-9.js",{"sha256":"84b40e5d13597986c9cb7e6b2a17ece1f8348d30a39ffc34287394b2386b0b5d","kind":"textNull","counter":false,"probes":1}],
]);

export const observer = {
  paths: [...cases.keys()],
  get: path => cases.get(path),
  monitor: monitorClassicFor,
};

function inspect(ctx,src) {
  return new Script(src,{ filename:"loop-inspection.js" }).runInContext(ctx,{ timeout:1000 });
}

const boxes = new Map([
  ["boolean",["boolObj","Boolean",false]],
  ["numberNan",["numObj","Number",NaN]],
  ["numberPositiveZero",["numObj","Number",0]],
  ["numberNegativeZero",["numObj","Number",-0]],
  ["number12",["numObj","Number",12]],
  ["textEmpty",["strObj","String",""]],
  ["textUndefined",["strObj","String","undefined"]],
  ["textNull",["strObj","String","null"]],
  ["text1",["strObj","String","1"]],
]);

function inspectState(ctx,{ kind,counter },path) {
  assert.equal(ctx.i,0,path);
  assert.equal(Object.hasOwn(ctx,"i"),true,path);
  assert.equal(Object.hasOwn(ctx,"count"),counter,path);
  assert.equal(Object.hasOwn(ctx,"accessed"),!counter,path);
  if (counter) assert.equal(ctx.count,0,path);
  else assert.equal(ctx.accessed,true,path);
  const box = boxes.get(kind);
  const binding = kind === "literal" ? "obj" : box?.[0];
  for (const name of ["obj","numObj","strObj","boolObj"]) {
    assert.equal(Object.hasOwn(ctx,name),name === binding,path);
  }
  if (box) {
    const [name,ctor,value] = box;
    const proto = inspect(ctx,ctor+".prototype");
    assert.equal(Object.getPrototypeOf(ctx[name]),proto,path);
    assert.equal(Reflect.apply(proto.valueOf,ctx[name],[]),value,path);
  }
  if (kind === "literal") {
    assert.equal(Object.getPrototypeOf(ctx.obj),inspect(ctx,"Object.prototype"),path);
    assert.deepEqual(Object.keys(ctx.obj),["value"],path);
    assert.equal(ctx.obj.value,false,path);
  }
}

function monitorClassicFor(ctx,row,mode,spec) {
  const { path } = row;
  assert.equal(cases.get(path),spec,path);
  assert.ok(mode === "sloppy" || mode === "strict",path);
  let seen = 0;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,receiver,args) {
      assert.equal(spec.counter,true,path);
      assert.equal(seen,0,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],0,path);
      assert.equal(args[1],0,path);
      assert.equal(args[2],"count",path);
      inspectState(ctx,spec,path);
      const value = Reflect.apply(fn,receiver,args);
      assert.equal(value,undefined,path);
      seen++;
      return value;
    }
  });
  ctx.assert = new Proxy(ctx.assert,{
    apply(fn,receiver,args) {
      assert.equal(spec.counter,false,path);
      assert.equal(seen,0,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],true,path);
      assert.equal(args[1],"accessed !== true",path);
      inspectState(ctx,spec,path);
      const value = Reflect.apply(fn,receiver,args);
      assert.equal(value,undefined,path);
      seen++;
      return value;
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(seen,spec.probes,path);
    inspectState(ctx,spec,path);
  };
}
