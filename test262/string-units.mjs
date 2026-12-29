import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/literals/string/S7.8.4_A2.1_T1.js",{"sha256":"d7eeafdd81cc3111a35a7949cef37e66a48bb0dbb4c02711fbb1104a7ffa6e24","profile":"stringUnits","kind":"upperU","probes":0}],
  ["test/language/literals/string/S7.8.4_A2.1_T2.js",{"sha256":"5da00ffaf98c42efe07b5c3e977d6cb30f823a5cfcfbf6be219fff4610278707","profile":"stringUnits","kind":"lowerU","probes":0}],
  ["test/language/literals/string/S7.8.4_A2.2_T1.js",{"sha256":"a6e27637bf9ffb727dc24a62962b57796209926e8234bb94f9a3002233c6fa9d","profile":"stringUnits","kind":"upperC","probes":0}],
  ["test/language/literals/string/S7.8.4_A2.2_T2.js",{"sha256":"11e4450f403158073a722472b48dd31e78982eb41946f12656f4da3c36157193","profile":"stringUnits","kind":"lowerC","probes":0}],
  ["test/language/literals/string/S7.8.4_A2.3_T1.js",{"sha256":"333a65b39c6921ea84fc08dc40640b99275328218d0f5c82c8f5840cbce17199","profile":"stringUnits","kind":"digits","probes":0}],
  ["test/language/literals/string/S7.8.4_A4.1_T1.js",{"sha256":"f402ecbd9ab3fd34d910cb7f3ed73bda6dc8f161a250746d53b1c6ba2df74314","profile":"stringUnits","kind":"controls","probes":0}],
  ["test/language/literals/string/S7.8.4_A4.1_T2.js",{"sha256":"a784886f23a6446d83820b3f184fa26b5625e145fbd1c9358b5535a1cf90f2a7","profile":"stringUnits","kind":"quotes","probes":0}],
  ["test/language/literals/string/S7.8.4_A4.2_T1.js",{"sha256":"74a60667178aac45dfa1888754bd781b040468384685b4fbb42998ea26759150","profile":"stringUnits","kind":"upperCode","probes":0}],
  ["test/language/literals/string/S7.8.4_A4.2_T3.js",{"sha256":"58173ecc07f28098ee91d69e8fadba27bc3e42029a15dd2bac2f17efd6cee4e0","profile":"stringUnits","kind":"lowerCode","probes":0}],
  ["test/language/literals/string/S7.8.4_A4.2_T5.js",{"sha256":"27af8be49bf95c9a130bdccef7ed5b6f2a749473d2d5d5e29999439daf101a88","profile":"stringUnits","kind":"upperCCode","probes":0}],
  ["test/language/literals/string/S7.8.4_A4.2_T7.js",{"sha256":"e88698ac6c217d2766322e042f00086edd4f1f44d8fdb4aedeb2ae9eba2b138d","profile":"stringUnits","kind":"lowerCCode","probes":0}],
  ["test/language/literals/string/S7.8.4_A5.1_T1.js",{"sha256":"dbf5f8695ddbb46b6c1a83e7bdbc1db925bfca0b1dac5e515f256d4a262dbc70","profile":"stringUnits","kind":"null","probes":0}],
  ["test/language/literals/string/S7.8.4_A6.1_T1.js",{"sha256":"ff20472ef5594c1b64fe2300d26899d424d6747ebb7e37e79ad8a36be793640e","profile":"stringUnits","kind":"hexValues","probes":0}],
  ["test/language/literals/string/S7.8.4_A6.1_T2.js",{"sha256":"304bce844ce94971de5bc2341c38738fcf7b54bf405c0f1d159f439b148efc2f","profile":"stringUnits","kind":"upperH","probes":0}],
  ["test/language/literals/string/S7.8.4_A6.1_T3.js",{"sha256":"8ab24fca30bce3b111a9907f2c28b20c4510cc91dcdcb468f096f8ac3394e099","profile":"stringUnits","kind":"lowerH","probes":0}],
  ["test/language/literals/string/S7.8.4_A6.3_T1.js",{"sha256":"3b3a4866c8b3dbad521716746fbe637b8aeaae25ece71a97b8f7016e8f56d169","profile":"stringUnits","kind":"hexAppend","probes":0}],
  ["test/language/literals/string/S7.8.4_A7.1_T1.js",{"sha256":"7a5dc3e9934309e06a809b9228f798170749c1c400fc136e8fa4ae8a7b83edc9","profile":"stringUnits","kind":"unicodeValues","probes":0}],
  ["test/language/literals/string/S7.8.4_A7.1_T2.js",{"sha256":"30b4024d167bea77a241157fd9e1ac4308e32533dae2acf1d46a929f8d83e814","profile":"stringUnits","kind":"upper2","probes":0}],
  ["test/language/literals/string/S7.8.4_A7.1_T3.js",{"sha256":"d4bbcb84a7eae30111218bd7ecf629cbf7385aa99717078e5606eb63fa000060","profile":"stringUnits","kind":"lower2","probes":0}],
  ["test/language/literals/string/S7.8.4_A7.3_T1.js",{"sha256":"99248655476c0535ce675a9330f079358db0eb214ecd9a327e85e50f82a2cf1b","profile":"stringUnits","kind":"unicodeAppend","probes":0}],
]);

const profiles = new Map([["stringUnits",{flags:[],modes:["sloppy","strict"]}]]);
export const { verifyEval, requireSource, trace } = pinned(cases,profiles);

const upper = "ABCDEFGHIJKLMNOPQRSTUVWXYZ";
const lower = "abcdefghijklmnopqrstuvwxyz";
const upperC = "АБВГДЕЖЗИЙКЛМНОПРСТУФХЦЧШЩЪЫЬЭЮЯЁ";
const lowerC = "абвгдежзийклмнопрстуфхцчшщъыьэюяё";
const pairs = new Map([
  ["upperU",["unicode",upper]],["lowerU",["hex",lower]],
  ["upperC",["unicode",upperC]],["lowerC",["unicode",lowerC]],
  ["digits",["unicode","0123456789"]],
  ["upperCode",["CharacterCode",upper]],["lowerCode",["CharacterCode","acdeghijklmopqswyz"]],
  ["upperCCode",["CharacterCode",upperC]],["lowerCCode",["CharacterCode",lowerC]],
  ["upperH",["hex",upper]],["lowerH",["hex",lower]],
  ["upper2",["unicode",upper]],["lower2",["unicode",lower]],
]);
const decimals = Array.from({length:16},(_,i) => String(i));
const scalar = new Map([
  ["controls",[8,9,10,11,12,13]],["quotes",[39,34,92]],["null",[0]],
  ["hexValues",decimals],["unicodeValues",decimals],
  ["hexAppend",decimals.slice(1)],["unicodeAppend",decimals.slice(1)],
]);

function plan(kind) {
  const entry = pairs.get(kind);
  if (!entry) return {args:scalar.get(kind)};
  const [left,letters] = entry;
  const convert = left === "CharacterCode";
  const right = convert ? "NonEscapeCharacter" : "character";
  const ys = [...letters], xs = convert ? ys.map(x => x.charCodeAt(0)) : ys;
  return {left,right,xs,ys,convert,args:convert ? xs : []};
}

function data(obj,name,value,configurable,path) {
  const d = Object.getOwnPropertyDescriptor(obj,name);
  assert.ok(d,path);
  assert.equal(d.configurable,configurable,path);
  assert.equal(d.enumerable,true,path);
  assert.equal(d.writable,true,path);
  assert.equal(d.value,value,path);
}
function array(ctx,name,items,path) {
  const a = ctx[name];
  data(ctx,name,a,false,path);
  assert.ok(Array.isArray(a),path);
  assert.equal(Object.getPrototypeOf(a),ctx.Array.prototype,path);
  assert.equal(a.length,items.length,path);
  assert.equal(Reflect.ownKeys(a).length,items.length+1,path);
  for (let i=0;i<items.length;i++) data(a,i,items[i],true,path);
  return a;
}

// Observe both indexed Gets and method calls in a second fresh realm.
// The original Script is observed independently with untouched columns.
function instrument(ctx,path,p) {
  const events = [];
  const expected = [];
  const receiver = ctx.String;
  const original = receiver.fromCharCode;
  receiver.fromCharCode = new Proxy(original,{
    apply(target,self,args) {
      assert.equal(self,receiver,path);
      assert.equal(args.length,1,path);
      const value = Reflect.apply(target,self,args);
      assert.equal(value,String.fromCharCode(args[0]),path);
      assert.equal(value.length,1,path);
      events.push(["call",args[0],value]);
      return value;
    }
  });
  if (p.left) {
    for (const name of [p.left,p.right]) {
      let a;
      Object.defineProperty(ctx,name,{
        configurable:true,
        get() { return a; },
        set(value) {
          assert.equal(a,undefined,path);
          assert.ok(Array.isArray(value),path);
          events.push(["init",name,value.length]);
          a = new Proxy(value,{
            get(target,key,receiver) {
              const result = Reflect.get(target,key,receiver);
              events.push([name,key,result]);
              return result;
            }
          });
        }
      });
    }
    expected.push(["init",p.left,p.xs.length],["init",p.right,p.ys.length]);
    for (let i=0;i<p.xs.length;i++) {
      expected.push([p.left,String(i),p.xs[i]]);
      if (p.convert) expected.push(["call",p.xs[i],p.ys[i]]);
      expected.push([p.right,String(i),p.ys[i]]);
    }
  } else {
    for (const x of p.args) expected.push(["call",x,String.fromCharCode(x)]);
  }
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(events.length,expected.length,path);
    for (let i=0;i<events.length;i++) {
      for (let j=0;j<3;j++) assert.equal(events[i][j],expected[i][j],path);
    }
  };
}

export const stringUnits = makeObserver(cases,(ctx,row,mode,spec,source) => {
  requireSource(row,spec,source);
  const path = row.path;
  const p = plan(spec.kind);
  const clear = noFailure(ctx,path);
  const intrinsic = ctx.String.fromCharCode;
  for (const name of ["index","unicode","hex","character","CharacterCode","NonEscapeCharacter"])
    assert.equal(name in ctx,false,path);
  return result => {
    assert.equal(result,undefined,path);
    clear();
    assert.equal(ctx.String.fromCharCode,intrinsic,path);
    if (p.left) {
      data(ctx,"index",p.xs.length,false,path);
      const xs = array(ctx,p.left,p.xs,path), ys = array(ctx,p.right,p.ys,path);
      assert.notEqual(xs,ys,path);
    } else assert.equal("index" in ctx,false,path);
    trace(row,mode,spec,source,t => instrument(t,path,p));
  };
});
