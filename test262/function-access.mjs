import { expectData } from "./annex-eval-common.mjs";
import { pinned, select } from "./function-checked.mjs";
import assert from "node:assert/strict";
import { makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/function/13.2-1-s.js",{"sha256":"7b0f65633ebaff859ade90375e4c84caa63d7f3fdef88b89f1d98b8333872951","profile":"functionAccess","dynamic":false,"local":false,"key":"caller","op":"instance"}],
  ["test/language/statements/function/13.2-10-s.js",{"sha256":"95af5565cae50f04d9e210f34a2ab6b6ac43910eafbdb74e5fde6f101a3f9879","profile":"functionAccess","dynamic":true,"local":false,"key":"caller","op":"write","value":41}],
  ["test/language/statements/function/13.2-11-s.js",{"sha256":"de698aefb220557ed979d6e828e8b48553c3a4b5fb34e3d59b49886ddd4aa881","profile":"functionAccess","dynamic":true,"local":false,"key":"caller","op":"enumerate"}],
  ["test/language/statements/function/13.2-12-s.js",{"sha256":"5fed50a5f38137bd060b2b770c26270dc173e627733f59a454170983973b5f26","profile":"functionAccess","dynamic":true,"local":false,"key":"caller","op":"receiver"}],
  ["test/language/statements/function/13.2-13-s.js",{"sha256":"a59ecd66b6b32421b711b049dcc5212c9fafedf7a04deb35364add114ac1fde1","profile":"functionAccess","dynamic":true,"local":false,"key":"arguments","op":"read"}],
  ["test/language/statements/function/13.2-14-s.js",{"sha256":"39af7d08f248e3c289025161e95f1648dd86be95f771371f8b1cf0fe3d714133","profile":"functionAccess","dynamic":true,"local":false,"key":"arguments","op":"write","value":41}],
  ["test/language/statements/function/13.2-15-s.js",{"sha256":"d6f0781c7bb5feab822a535ca448df5715c6f3f1acde202b2052dadb13f51789","profile":"functionAccess","dynamic":true,"local":false,"key":"arguments","op":"enumerate"}],
  ["test/language/statements/function/13.2-16-s.js",{"sha256":"6ae0940fad5ba55dabf52a17b521ba00590134b37b4b2dfdfbab0540e76ec285","profile":"functionAccess","dynamic":true,"local":false,"key":"arguments","op":"receiver"}],
  ["test/language/statements/function/13.2-17-s.js",{"sha256":"ac03412add9cd51d40814cc3e9ff05700abe594d01c1998eddabe051fe844f95","profile":"functionAccess","dynamic":true,"local":false,"key":"arguments","op":"read"}],
  ["test/language/statements/function/13.2-18-s.js",{"sha256":"b4374236412ac14b2b54230af43e3dda6d300b98dc9779ed7d690d4e205f565c","profile":"functionAccess","dynamic":true,"local":false,"key":"arguments","op":"write","value":41}],
  ["test/language/statements/function/13.2-19-b-3gs.js",{"sha256":"ae11dab93af21ba595e8670c6f329e5b43cf706a7cd7c22680a7a92131cce2f7","profile":"functionAccessStrict","dynamic":false,"local":false,"key":"caller","op":"write","name":"_13_2_19_b_3_gs","value":1}],
  ["test/language/statements/function/13.2-19-s.js",{"sha256":"5a999d246e5ddb140ed86963ec72c36a328acb391f291400bd83e65bb9c2ae38","profile":"functionAccess","dynamic":true,"local":false,"key":"arguments","op":"enumerate"}],
  ["test/language/statements/function/13.2-2-s.js",{"sha256":"143b14ebdd350e320611d7d65bdc3d2a3eec39c4d313d5e7ff4d65079c187cbc","profile":"functionAccessStrict","dynamic":false,"local":true,"key":"caller","op":"write","value":20}],
  ["test/language/statements/function/13.2-20-s.js",{"sha256":"f88e43a8c136b8943075ddd3495140632ea4f014411fe5711dc9cf2f5f497a5f","profile":"functionAccessSloppy","dynamic":true,"local":false,"key":"arguments","op":"receiver"}],
  ["test/language/statements/function/13.2-21-s.js",{"sha256":"dff4c6553c965650aeab31bc4e9057953fa100e068fb638e886395255bad0722","profile":"functionAccessSloppy","dynamic":false,"local":false,"key":"caller","op":"read"}],
  ["test/language/statements/function/13.2-22-s.js",{"sha256":"8ac99645b1ed7bc23a268591d5fb719283f5896e5a0fe46d998c02493d0da18d","profile":"functionAccessSloppy","dynamic":false,"local":false,"key":"caller","op":"write","value":41}],
  ["test/language/statements/function/13.2-23-s.js",{"sha256":"a6ff382bc0ec4cd5524dbbcc47b4452bf84090829c10a5c7c7789ee0453c483b","profile":"functionAccessSloppy","dynamic":false,"local":false,"key":"caller","op":"enumerate"}],
  ["test/language/statements/function/13.2-24-s.js",{"sha256":"467f5c3cdad11db49b9836dd47b467598e6c6094042ef7c489fd90039614d047","profile":"functionAccessSloppy","dynamic":false,"local":false,"key":"caller","op":"receiver"}],
  ["test/language/statements/function/13.2-25-s.js",{"sha256":"a16ba49edb0fe1f41cfc9218b46a99a560e9186c164a9c03559169b92040b145","profile":"functionAccessSloppy","dynamic":false,"local":false,"key":"arguments","op":"read"}],
  ["test/language/statements/function/13.2-26-s.js",{"sha256":"a3c711d15543358bb96d6a516b0f498a4fbef63422696f55a5e1b2d22e8e7a36","profile":"functionAccessSloppy","dynamic":false,"local":false,"key":"arguments","op":"write","value":41}],
  ["test/language/statements/function/13.2-27-s.js",{"sha256":"2a6fa7a1dba4f5da3282c234eb04bedfbed1f9358ce333eb81b0591a51f760b0","profile":"functionAccessSloppy","dynamic":false,"local":false,"key":"arguments","op":"enumerate"}],
  ["test/language/statements/function/13.2-28-s.js",{"sha256":"919137d2e350e644ee215b5da71639ea9fd70216847fc4a972bcfa8f2de88005","profile":"functionAccessSloppy","dynamic":false,"local":false,"key":"arguments","op":"receiver"}],
  ["test/language/statements/function/13.2-3-s.js",{"sha256":"b3276c289fbbe4d43401a3c9bf0fc92d5a526e8add33259f1166c1f408e3c99b","profile":"functionAccess","dynamic":false,"local":false,"key":"arguments","op":"instance"}],
  ["test/language/statements/function/13.2-30-s.js",{"sha256":"0f27073e05ac349d093a36aadec6454c4ee80311bc32d86198a315c5effcbfef","profile":"functionAccess","dynamic":false,"local":false,"key":"both","op":"bind"}],
  ["test/language/statements/function/13.2-4-s.js",{"sha256":"d50e73042728160bc6a2ad131b4971ff60387efae2ad7da99a0e996cb05cddb3","profile":"functionAccessStrict","dynamic":false,"local":true,"key":"arguments","op":"write","value":20}],
  ["test/language/statements/function/13.2-5-s.js",{"sha256":"83cd1bb7d3570e9d5ce52beda0a82e20b6cdf0b73cb4cc8157105c524db6bdc2","profile":"functionAccessSloppy","dynamic":true,"local":false,"key":"caller","op":"read"}],
  ["test/language/statements/function/13.2-6-s.js",{"sha256":"e84a311507fec654c8cb879e584331641993ede3cfdf9c287f8cb564e4a3813d","profile":"functionAccessSloppy","dynamic":true,"local":false,"key":"caller","op":"write","value":41}],
  ["test/language/statements/function/13.2-7-s.js",{"sha256":"1550bfc8b9ef54b1e7b2e9a7a4b99f80ac7edea1bab06cc53b9f2688ffbdae36","profile":"functionAccessSloppy","dynamic":true,"local":false,"key":"caller","op":"enumerate"}],
  ["test/language/statements/function/13.2-8-s.js",{"sha256":"cd80afcd1aa9103d942406b0b9b2b0d65b26a10c9e04f5a35b7cf52a04fbf076","profile":"functionAccessSloppy","dynamic":true,"local":false,"key":"caller","op":"receiver"}],
  ["test/language/statements/function/13.2-9-s.js",{"sha256":"6c1a90499013305791025b1dec200407881553832fd14b0d708de5bacf85fb39","profile":"functionAccessSloppy","dynamic":true,"local":false,"key":"caller","op":"read"}],
  ["test/language/statements/function/S13.2_A6_T1.js",{"sha256":"6b511981aeaff185061e27f016a8b8e1cc4c65653c42c7251eacf10d3b33fc0d","profile":"functionAccessStrict","dynamic":false,"local":false,"key":"caller","op":"descriptor"}],
  ["test/language/statements/function/S13.2_A6_T2.js",{"sha256":"a6065fe1c517d52a32676e45ec678ecd14a777b0e5af57e755ae17335996d482","profile":"functionAccessStrict","dynamic":false,"local":false,"key":"arguments","op":"descriptor"}],
  ["test/language/statements/function/S13.2_A7_T1.js",{"sha256":"2db002c0957186ba269f8eb1c7effd7239e8bc85aa251c36a885d52e4bbb5498","profile":"functionAccessStrict","dynamic":false,"local":false,"key":"caller","op":"own"}],
  ["test/language/statements/function/S13.2_A7_T2.js",{"sha256":"cbad7e6e68076699f4c2a156169fcb37c6a92413c3acdbdde47550693048bce5","profile":"functionAccessStrict","dynamic":false,"local":false,"key":"arguments","op":"own"}],
  ["test/language/statements/function/S13.2_A8_T1.js",{"sha256":"9acd39ce9befaef742e76a6c80dcea1eda243d6b560a4b6c4b9f9f67e476e6f7","profile":"functionAccessStrict","dynamic":false,"local":false,"key":"caller","op":"has"}],
  ["test/language/statements/function/S13.2_A8_T2.js",{"sha256":"d7c8e00b8e2242b56767eafb4eb702412dbb9d376e528ae8ac457800791738c1","profile":"functionAccessStrict","dynamic":false,"local":false,"key":"arguments","op":"has"}],
]);


const profiles = new Map([
  ["functionAccess",{flags:[],modes:["sloppy","strict"]}],
  ["functionAccessStrict",{flags:["onlyStrict"],modes:["strict"]}],
  ["functionAccessSloppy",{flags:["noStrict"],modes:["sloppy"]}]
]);
export const {permitsEval,verifyEval,requireSource,trace} = pinned(cases,profiles);

function expectedPairs(spec) {
  if (spec.op === "instance") return [[12,12,"obj."+spec.key]];
  if (spec.op === "bind") return ["caller","arguments"].map(key => [
    false,false,'Functions created using Function.prototype.bind() do not have own property "' + key + '"'
  ]);
  return [];
}

function events(spec) {
  if (spec.op === "bind") return [
    ["caller","read"],["caller","write"],["arguments","read"],["arguments","write"]
  ];
  if (spec.op === "read" || spec.op === "write") return [[spec.key,spec.op]];
  return [];
}

function captures(ctx,path,spec) {
  const proto = ctx.Function.prototype;
  const error = ctx.TypeError;
  const clean = noFailure(ctx,path);
  const expected = events(spec);
  const assigned = [];
  let cursor = 0, invoked = 0;
  function record(key,kind,fn) {
    return new Proxy(fn,{
      apply(original,receiver,args) {
        assert.ok(cursor < expected.length,path);
        const [member,operation] = expected[cursor++];
        assert.equal(key,member,path);
        assert.equal(kind,operation,path);
        assert.equal(typeof receiver,"function",path);
        assert.equal(Object.getPrototypeOf(receiver),proto,path);
        if (spec.local) assert.equal(receiver.name,"foo",path);
        else assert.equal(receiver,spec.op === "bind" ? ctx.bound : ctx[spec.name ?? "foo"],path);
        assert.equal(args.length,kind === "read" ? 0 : 1,path);
        if (kind === "write") {
          if (spec.op === "bind") {
            assert.equal(Object.getPrototypeOf(args[0]),ctx.Object.prototype,path);
            assert.equal(Reflect.ownKeys(args[0]).length,0,path);
            assigned.push(args[0]);
          } else assert.equal(args[0],spec.value,path);
        }
        try {
          Reflect.apply(original,receiver,args);
        } catch (e) {
          assert.equal(e.constructor,error,path);
          throw e;
        }
        assert.fail(path);
      }
    });
  }
  for (const key of ["caller","arguments"]) {
    const d = Object.getOwnPropertyDescriptor(proto,key);
    assert.equal(d.configurable,true,path);
    assert.equal(d.enumerable,false,path);
    Object.defineProperty(proto,key,{...d,get:record(key,"read",d.get),set:record(key,"write",d.set)});
  }
  if (spec.op === "receiver") {
    const call = Object.getOwnPropertyDescriptor(proto,"call");
    const value = new Proxy(call.value,{
      apply(fn,receiver,args) {
        if (receiver === ctx.foo) {
          assert.equal(args.length,1,path);
          assert.equal(args[0],receiver,path);
          invoked++;
        }
        return Reflect.apply(fn,receiver,args);
      }
    });
    Object.defineProperty(proto,"call",{...call,value});
  }
  return () => {
    clean();
    assert.equal(cursor,expected.length,path);
    assert.equal(invoked,spec.op === "receiver" ? 1 : 0,path);
    if (spec.op === "bind") {
      assert.equal(assigned.length,2,path);
      assert.notEqual(assigned[0],assigned[1],path);
    }
  };
}

function monitor(ctx,row,mode,spec,source) {
  const {path} = row;
  requireSource(row,spec,source);
  const fnProto = ctx.Function.prototype, objectProto = ctx.Object.prototype;
  const error = ctx.TypeError;
  const clean = noFailure(ctx,path);
  const complete = sameChecks(ctx,path,expectedPairs(spec));
  const expected = events(spec);
  let count = 0;
  ctx.assert.notSameValue = new Proxy(ctx.assert.notSameValue,{apply() { assert.fail(path); }});
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,receiver,args) {
      assert.equal(args.length,2,path);
      assert.equal(args[0],error,path);
      assert.equal(typeof args[1],"function",path);
      count++;
      const value = Reflect.apply(fn,receiver,args);
      assert.equal(value,undefined,path);
      return value;
    }
  });
  return result => {
    complete();
    clean();
    assert.equal(count,expected.length,path);
    assert.equal(result,spec.op === "own" ? false : spec.op === "has" ? true : undefined,path);
    if (spec.op === "enumerate") expectData(path,ctx,"tempIndex",undefined,true,true,false);
    else assert.equal("tempIndex" in ctx,false,path);
    if (spec.op === "instance") {
      assert.equal(Object.getPrototypeOf(ctx.obj),ctx.foo.prototype,path);
      assert.equal(Object.getPrototypeOf(ctx.foo.prototype),objectProto,path);
      expectData(path,ctx.obj,spec.key,12,true,true,true);
    } else if (spec.local) assert.equal("foo" in ctx,false,path);
    else if (!["descriptor","own","has"].includes(spec.op)) {
      const bound = spec.op === "bind";
      const name = spec.name ?? "foo";
      const fun = ctx[bound ? "bound" : name];
      assert.equal(Object.getPrototypeOf(fun),fnProto,path);
      expectData(path,fun,"name",bound ? "bound target" : spec.dynamic ? "anonymous" : name,false,false,true);
      expectData(path,fun,"length",0,false,false,true);
      for (const key of ["caller","arguments"]) {
        assert.equal(Object.hasOwn(fun,key),false,path);
        assert.equal(key in fun,true,path);
      }
      if (bound) assert.equal(Object.hasOwn(fun,"prototype"),false,path);
      else expectData(path,fun,"prototype",fun.prototype,true,false,false);
    }
    trace(row,mode,spec,source,realm => captures(realm,path,spec));
  };
}
export const functionAccess = makeObserver(select(cases,"functionAccess"),monitor);
export const functionAccessSloppy = makeObserver(select(cases,"functionAccessSloppy"),monitor);
export const functionAccessStrict = makeObserver(select(cases,"functionAccessStrict"),monitor);
