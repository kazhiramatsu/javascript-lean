import assert from "node:assert/strict";
import { makeObserver, noFailure, sameChecks, bindings } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/directive-prologue/10.1.1-28-s.js",{"sha256":"d03575237ace9e83fe29359a9127ef14f48ab7804073f944e3c649b202e4a61b","kind":"duplicate","probes":1,"profile":"directiveWrite","raises":false,"fn":null}],
  ["test/language/directive-prologue/func-decl-final-runtime.js",{"sha256":"1b96ca8586e524d2e65d263fe5c2b147630a6774abc821760ee66c660dac14ea","kind":"function","probes":1,"profile":"directiveWrite","raises":false,"fn":"fun"}],
  ["test/language/directive-prologue/func-decl-inside-func-decl-runtime.js",{"sha256":"287e52a54b0d2d1276397f81205cafb9740a266902b7b1692cd957bc67d701c6","kind":"function","probes":1,"profile":"directiveWrite","raises":true,"fn":"testcase"}],
  ["test/language/directive-prologue/func-decl-no-semi-runtime.js",{"sha256":"0c289fbce3765826b00b649d045d138291b69f9e734d9f3fd61b3dbffa4d6110","kind":"function","probes":1,"profile":"directiveWrite","raises":true,"fn":"fun"}],
  ["test/language/directive-prologue/func-decl-not-first-runtime.js",{"sha256":"8c62c4da1186a88a883956eaaa6bcdf6a9f5bf02942f5b19c0c833095e3a79b5","kind":"function","probes":1,"profile":"directiveWrite","raises":false,"fn":"fun"}],
  ["test/language/directive-prologue/func-decl-runtime.js",{"sha256":"716e39e709d825afeb99e0c3f4b043bc2a4ba06b337960f2df184381571fc2e0","kind":"function","probes":1,"profile":"directiveWrite","raises":true,"fn":"fun"}],
  ["test/language/directive-prologue/func-expr-final-runtime.js",{"sha256":"7bed8956cf541a0d3f6213061f0c735389f50eeacaf971405d8ba5076bd305bb","kind":"function","probes":1,"profile":"directiveWrite","raises":false,"fn":null}],
  ["test/language/directive-prologue/func-expr-inside-func-decl-runtime.js",{"sha256":"5ca108b913b6b77c89fda4473fa31b4b3802d04bb23c25b056738ce46967411e","kind":"function","probes":1,"profile":"directiveWrite","raises":true,"fn":"testcase"}],
  ["test/language/directive-prologue/func-expr-no-semi-runtime.js",{"sha256":"abbcee739689d40bcee74344aa824d1bbb9ddbf71257d9bb050e4d7899fe25be","kind":"function","probes":1,"profile":"directiveWrite","raises":true,"fn":null}],
  ["test/language/directive-prologue/func-expr-not-first-runtime.js",{"sha256":"0490bcb9e0f0db8bd0b3641a07cde4c08daee6fa2507a0bc6d82b89800ba1609","kind":"function","probes":1,"profile":"directiveWrite","raises":false,"fn":null}],
  ["test/language/directive-prologue/func-expr-runtime.js",{"sha256":"f552eae0d6298d0370ccf3ef66dd6367d957aa622888ba915dcbac9b679b496a","kind":"function","probes":1,"profile":"directiveWrite","raises":true,"fn":null}],
  ["test/language/directive-prologue/get-accsr-inside-func-expr-runtime.js",{"sha256":"e3cafaa1d177c3785c96194f78a2f8efac4f81caff4d3978e77898cd74843783","kind":"getter","probes":1,"profile":"directiveWrite","raises":true,"fn":null}],
  ["test/language/directive-prologue/get-accsr-not-first-runtime.js",{"sha256":"5c406859093d2b2661629a1a1830942d041ca11d4519d2557b33f45edf18c083","kind":"getter","probes":2,"profile":"directiveWrite","raises":false,"fn":null}],
  ["test/language/directive-prologue/get-accsr-runtime.js",{"sha256":"515072fdae8dbc157f2c501342a471737b6225ed6c4e01c6c4ac64fd71e0f4c4","kind":"getter","probes":1,"profile":"directiveWrite","raises":true,"fn":null}],
  ["test/language/directive-prologue/set-accsr-inside-func-expr-runtime.js",{"sha256":"5288057dad32850fccb6a618744f1316c591683874c8026df423c93cddc00eb4","kind":"setter","probes":2,"profile":"directiveWrite","raises":true,"fn":null}],
  ["test/language/directive-prologue/set-accsr-not-first-runtime.js",{"sha256":"896aa5c46ebe50e54f13b162770766ae9d3dfd608583f6232ffa7bc74de50def","kind":"setter","probes":2,"profile":"directiveWrite","raises":true,"fn":null}],
  ["test/language/directive-prologue/set-accsr-runtime.js",{"sha256":"179859f37dd51c179f32c5ddb5e796359d9ccb07024fdf2584d61bdd6a05bb29","kind":"ignored","probes":1,"profile":"directiveWrite","raises":true,"fn":null}],
]);

function monitor(ctx,row,mode,spec) {
  const {path} = row;
  assert.equal(mode,"sloppy",path);
  assert.deepEqual(row.flags,["noStrict"],path);
  const {kind,raises,fn} = spec;
  const names = ["test262unresolvable","obj","data","fun","testcase","temp","_10_1_1_28_s"];
  for (const name of names) assert.equal(name in ctx,false,path);
  const C = ctx.ReferenceError;
  const fnProto = ctx.Function.prototype;
  const noTestError = noFailure(ctx,path);
  const checks = [];
  if (kind === "setter") checks.push(["data","data","data unchanged"]);
  if (kind === "duplicate") checks.push(["overrideData","overrideData","data"]);
  if (kind === "getter" && !raises) checks.push([11,11,"obj.accProperty"]);
  if (!raises && kind !== "duplicate") checks.push([null,null]);
  const done = sameChecks(ctx,path,checks);
  assert.equal(checks.length + Number(raises),spec.probes,path);

  const events = [];
  let targetObject,accessor,innerError,outerError;
  const field = kind === "getter" ? "get" : "set";
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(target,receiver,args) {
      assert.equal(raises,true,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],C,path);
      const callback = new Proxy(args[1],{
        apply(call,self,params) {
          assert.equal(params.length,0,path);
          events.push("callback");
          try { return Reflect.apply(call,self,params); }
          catch (e) {
            assert.equal(Object.getPrototypeOf(e),C.prototype,path);
            assert.equal(e.constructor,C,path);
            events.push("throw");
            outerError = e;
            throw e;
          }
        },
      });
      return Reflect.apply(target,receiver,[C,callback]);
    },
  });
  if (kind !== "function") {
    ctx.Object.defineProperty = new Proxy(ctx.Object.defineProperty,{
      apply(target,receiver,args) {
        assert.equal(args.length,3,path);
        assert.equal(args[1],"accProperty",path);
        assert.deepEqual(Reflect.ownKeys(args[2]),[field],path);
        targetObject = args[0];
        const fn = args[2][field];
        assert.equal(Object.getPrototypeOf(fn),fnProto,path);
        assert.equal(fn.length,kind === "setter" || kind === "duplicate" ? 1 : 0,path);
        accessor = new Proxy(fn,{
          apply(call,self,params) {
            events.push("access");
            assert.equal(self,targetObject,path);
            assert.deepEqual([...params],field === "get" ? [] : ["overrideData"],path);
            assert.equal("test262unresolvable" in ctx,false,path);
            try {
              const result = Reflect.apply(call,self,params);
              assert.equal(result,field === "get" ? 11 : undefined,path);
              events.push("return");
              return result;
            } catch(e) {
              innerError = e;
              events.push("abrupt");
              throw e;
            }
          },
        });
        args[2][field] = accessor;
        const out = Reflect.apply(target,receiver,args);
        assert.equal(out,targetObject,path);
        events.push("define");
        return out;
      },
    });
  }
  return output => {
    assert.equal(output,undefined,path);
    noTestError();
    done();
    const order = raises ? ["callback"] : [];
    if (kind !== "function") {
      order.push("define","access",raises?"abrupt":"return");
      const desc = Object.getOwnPropertyDescriptor(targetObject,"accProperty");
      assert.equal(desc[field],accessor,path);
      assert.equal(desc[field === "get" ? "set" : "get"],undefined,path);
      assert.equal(desc.enumerable,false,path);
      assert.equal(desc.configurable,false,path);
      if (raises) assert.equal(innerError,outerError,path);
    }
    if (raises) order.push("throw");
    assert.deepEqual(events,order,path);
    const globals = new Map();
    if (fn) {
      const f = ctx[fn];
      assert.equal(Object.getPrototypeOf(f),fnProto,path);
      assert.equal(f.name,fn,path);
      assert.equal(f.length,0,path);
      globals.set(fn,f);
    }
    if (kind !== "function" && !raises) globals.set("obj",targetObject);
    if (kind === "setter") globals.set("data","data");
    if (kind === "duplicate") globals.set("data","overrideData");
    bindings(ctx,path,names.filter(n=>n!=="test262unresolvable"),globals);
    const leak = Object.getOwnPropertyDescriptor(ctx,"test262unresolvable");
    if (!raises && kind !== "duplicate") {
      assert.ok(leak && leak.value === null && leak.writable && leak.enumerable && leak.configurable,path);
    } else assert.equal(leak,undefined,path);
  };
}

export const directiveWrite = makeObserver(cases,monitor);
