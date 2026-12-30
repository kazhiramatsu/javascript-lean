import assert from "node:assert/strict";
import { Script } from "node:vm";
import { bindings, instrument, makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/annexB/built-ins/escape/empty-string.js",{"sha256":"cfd0432c866c2b69fd7bbbb6fcc90752cdd48beec67d2903d81efa9590e30620","kind":"escape","probes":1,"profile":"annexEscape","passthrough":false,"messages":false}],
  ["test/annexB/built-ins/escape/escape-above-astral.js",{"sha256":"0532e974f1cc2ca96dba74758d2032c45231a90ac77da1562a1da49ba8f32f8c","kind":"escape","probes":1,"profile":"annexEscape","passthrough":false,"messages":true}],
  ["test/annexB/built-ins/escape/escape-above.js",{"sha256":"680ff0f12cae8b2f53d993be8a56443b506b81115aa6fd3244426019dd9c11df","kind":"escape","probes":3,"profile":"annexEscape","passthrough":false,"messages":true}],
  ["test/annexB/built-ins/escape/escape-below.js",{"sha256":"c590970920ab9d57a4b19dc4ca081041bf4bdf6c1f633c0f79e0fa792ab88e1e","kind":"escape","probes":8,"profile":"annexEscape","passthrough":false,"messages":true}],
  ["test/annexB/built-ins/escape/unmodified.js",{"sha256":"71403514003cda283aefb05773966b1f03f3d8cdec763036ae0cab7efb7c4b45","kind":"escape","probes":1,"profile":"annexEscape","passthrough":true,"messages":false}],
  ["test/annexB/built-ins/unescape/empty-string.js",{"sha256":"36ecedfa2a37c1f1e97e8b027eacf437ffda6fe8b48016c98bc331e30ddba357","kind":"unescape","probes":1,"profile":"annexEscape","passthrough":false,"messages":false}],
  ["test/annexB/built-ins/unescape/four-ignore-bad-u.js",{"sha256":"2177be6370d0dd7ceff9939d23d47f2d973bbfeaf7b081eb4289150e5d5a0550","kind":"unescape","probes":4,"profile":"annexEscape","passthrough":false,"messages":false}],
  ["test/annexB/built-ins/unescape/four-ignore-end-str.js",{"sha256":"d118e2b405234f5e53736eeba6c91d609e643beba52e41e802ea6a4c1f46b382","kind":"unescape","probes":67,"profile":"annexEscape","passthrough":false,"messages":false}],
  ["test/annexB/built-ins/unescape/four-ignore-non-hex.js",{"sha256":"4043e0b179e03ec959cb72e6c281253dbdbdefe93fa87f4ade72c66812458c33","kind":"unescape","probes":17,"profile":"annexEscape","passthrough":false,"messages":false}],
  ["test/annexB/built-ins/unescape/four.js",{"sha256":"5de6c58ee9b172f448968df48e2911d2a36fecc3e7e35753af39f010a8934cb4","kind":"unescape","probes":43,"profile":"annexEscape","passthrough":false,"messages":true}],
  ["test/annexB/built-ins/unescape/two-ignore-end-str.js",{"sha256":"551179781b1aaa1be7a4e272c6f47a13fbd9e9639908525eaa4052f0c354daa3","kind":"unescape","probes":23,"profile":"annexEscape","passthrough":false,"messages":false}],
  ["test/annexB/built-ins/unescape/two-ignore-non-hex.js",{"sha256":"98ff73e95dbb7146fdfe15b8555ae7d01b1caf307ce23fc7ee9f2a4c12b9464c","kind":"unescape","probes":9,"profile":"annexEscape","passthrough":false,"messages":false}],
  ["test/annexB/built-ins/unescape/two.js",{"sha256":"2ff34a84af3bc0058f069ea677b49b4c8190e3780541f827ce47249fb8f733d8","kind":"unescape","probes":39,"profile":"annexEscape","passthrough":false,"messages":true}],
]);


const plain="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789@*_+-./";

export function encodedUnits(input) {
  let output="";
  for (let i=0;i<input.length;i++) {
    const unit=input.charCodeAt(i);
    if (plain.includes(input[i])) output+=input[i];
    else {
      const h=unit.toString(16).toUpperCase();
      output+=unit<256 ? "%"+h.padStart(2,"0") : "%u"+h.padStart(4,"0");
    }
  }
  return output;
}

export function decodedUnits(input) {
  let output="";
  for (let i=0;i<input.length;) {
    const c=input[i++];
    if (c==="%") {
      const wide=input[i]==="u";
      const width=wide?4:2;
      const pos=i+Number(wide);
      const h=input.slice(pos,pos+width);
      if (h.length===width && /^[0-9A-Fa-f]+$/.test(h)) {
        output+=String.fromCharCode(Number.parseInt(h,16));
        i=pos+width;
        continue;
      }
    }
    output+=c;
  }
  return output;
}

function auxiliary(ctx,spec,path) {
  const k=spec.kind;
  const inner=ctx[k];
  let calls=0, checked=0, pending;
  ctx[k]=new Proxy(inner,{
    apply(target,base,args) {
      assert.equal(calls,checked,path);
      assert.ok(calls<spec.probes,path);
      assert.equal(args.length,1,path);
      assert.equal(typeof args[0],"string",path);
      if (spec.passthrough) assert.equal(args[0],plain,path);
      const actual=Reflect.apply(target,base,args);
      const expected=k==="escape"?encodedUnits(args[0]):decodedUnits(args[0]);
      assert.equal(actual,expected,path);
      if (k==="escape") {
        assert.equal(decodedUnits(actual),args[0],path);
        assert.ok(actual.length>=args[0].length && actual.length<=args[0].length*6,path);
        assert.match(actual,/^[\x00-\x7f]*$/,path);
      } else assert.ok(actual.length<=args[0].length,path);
      pending=actual;
      calls++;
      return actual;
    }
  });
  const check=new Script("assert").runInContext(ctx,{timeout:1000});
  newHook(check,(args)=>{
    assert.equal(calls,checked+1,path);
    assert.equal(args[0],pending,path);
    assert.equal(args[1],pending,path);
    checked++;
  });
  return result=>{
    assert.equal(result,undefined,path);
    assert.equal(calls,spec.probes,path);
    assert.equal(checked,calls,path);
    ctx[k]=inner;
  };
}

function newHook(check,visit) {
  check.sameValue=new Proxy(check.sameValue,{
    apply(fn,base,args) {
      visit(args);
      return Reflect.apply(fn,base,args);
    }
  });
}

function monitor(ctx,row,mode,spec,source) {
  const {path}=row;
  const original=ctx[spec.kind];
  assert.equal(typeof original,"function",path);
  assert.equal(original.name,spec.kind,path);
  assert.equal(original.length,1,path);
  assert.equal("passthrough" in ctx,false,path);
  let count=0;
  newHook(ctx.assert,args=>{
    assert.equal(args.length,spec.messages?3:2,path);
    assert.equal(typeof args[0],"string",path);
    assert.equal(args[0],args[1],path);
    if (spec.messages) assert.equal(typeof args[2],"string",path);
    count++;
  });
  return value=>{
    assert.equal(value,undefined,path);
    assert.equal(count,spec.probes,path);
    assert.equal(ctx[spec.kind],original,path);
    bindings(ctx,path,["passthrough"],new Map(spec.passthrough?[["passthrough",plain]]:[]));
    instrument(row,mode,spec,source,other=>{
      return auxiliary(other,spec,path);
    });
  };
}
export const annexEscape=makeObserver(cases,monitor);
