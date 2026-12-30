import assert from "node:assert/strict";
import { pinned, select } from "./function-checked.mjs";
import { makeObserver } from "./try-flow.mjs";
import { traceSyntaxErrors } from "./sm-eval-syntax.mjs";

const cases = new Map([
  ["test/staging/sm/strict/deprecated-octal-noctal-tokens.js",{"sha256":"feba822f336a36d671e50236b2950598e2333fef75a5ec1d07401fe16175fa30","kind":"tokens","probes":7,"profile":"smStrictPrologue","dynamic":true}],
  ["test/staging/sm/strict/directive-prologue-01.js",{"sha256":"ca1096c9518483f5f68e1841796b655d57feef98b4654e4069dc4b33e64214c3","kind":"controls","probes":4,"profile":"smStrictPrologueSloppy","dynamic":true}],
]);

const profiles=new Map([
  ["smStrictPrologue",{flags:[],modes:["sloppy","strict"]}],
  ["smStrictPrologueSloppy",{flags:["noStrict"],modes:["sloppy"]}]
]);
const gate=pinned(cases,profiles);
export const permitsEval=(row,profile)=>row.features?.length===0 && gate.permitsEval(row,profile);
export function verifyEval(row,profile,harness) {
  if (!profiles.has(profile)) return false;
  assert.deepEqual(row.features,[],row.path);
  return gate.verifyEval(row,profile,harness);
}

const literal='"0"-prefixed octal literals are deprecated; use the "0o" prefix instead';
const octal="octal escape sequences can't be used in untagged template literals or in strict mode code";
const decimal="the escapes \\8 and \\9 can't be used in untagged template literals or in strict mode code";
const first="wrong error for octal-escape before strict directive in eval";
const second="wrong error for octal-escape before strict directive in Function";
const nested=first+" of function";
const helpers=new Map([
  ["JSMSG_DEPRECATED_OCTAL_LITERAL",literal],
  ["JSMSG_DEPRECATED_OCTAL_ESCAPE",octal],
  ["JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE",decimal]
]);

function complete(ctx,path,controls) {
  const proto=ctx.Function.prototype;
  const direct=ctx.eval;
  const names=["notAnError1","notAnError2","notAnError3","f","g","invalid",
    ...helpers.keys(),"checkAfter","checkPrologue"];
  for (const name of names) assert.equal(name in ctx,false,path);
  function own(name,deletable) {
    const d=Object.getOwnPropertyDescriptor(ctx,name);
    assert.equal(d?.writable,true,path);
    assert.equal(d.enumerable,true,path);
    assert.equal(d.configurable,deletable,path);
    return d.value;
  }
  function callable(fn,name,arity) {
    assert.equal(typeof fn,"function",path);
    assert.equal(Object.getPrototypeOf(fn),proto,path);
    assert.equal(fn.length,arity,path);
    assert.equal(fn.name,name,path);
    assert.equal(fn.prototype.constructor,fn,path);
    return fn;
  }
  return result=>{
    assert.equal(ctx.eval,direct,path);
    const all=controls?["notAnError1","notAnError3"]:[...helpers.keys(),"checkAfter","checkPrologue"];
    for (const name of names) assert.equal(name in ctx,all.includes(name),path);
    if (controls) {
      const a=callable(own("notAnError1",true),"notAnError1",0);
      const b=callable(own("notAnError3",false),"notAnError3",0);
      const c=callable(result,"anonymous",0);
      assert.equal(new Set([a,b,c]).size,3,path);
      assert.equal(new Set([a.prototype,b.prototype,c.prototype]).size,3,path);
    } else {
      assert.equal(result,undefined,path);
      for (const [name,text] of helpers) assert.equal(own(name,false),text,path);
      for (const name of ["checkAfter","checkPrologue"]) callable(own(name,false),name,2);
    }
  };
}

function install(ctx,row,mode,spec,source) {
  const {path}=row;
  gate.requireSource(row,spec,source);
  assert.ok(permitsEval(row,spec.profile),path);
  const controls=spec.kind==="controls";
  const finish=complete(ctx,path,controls);
  return result=>{
    finish(result);
    gate.trace(row,mode,spec,source,fresh=>{
      const done=complete(fresh,path,controls);
      const check=traceSyntaxErrors(fresh,path,controls?[first,second,nested,nested]:
        [decimal,octal,decimal,literal,decimal,octal,decimal]);
      const F=fresh.Function;
      const calls=[];
      if (controls) fresh.Function=new Proxy(F,{
        apply(fn,self,args) {
          const call={args:[...args]};
          calls.push(call);
          try { call.result=Reflect.apply(fn,self,args);return call.result; }
          catch(error) { call.error=error;throw error; }
        }
      });
      return value=>{
        if (controls) fresh.Function=F;
        done(value);
        check();
        if (controls) {
          assert.deepEqual(calls.map(c=>c.args),[
            [" '\\145'; 'use strict'; "],
            [" function f(){ '\\145'; 'use strict'; } "],
            ["function notAnError2() { 5; '\\145'; function g() { 'use strict'; } }"]
          ],path);
          for (const c of calls.slice(0,2)) {
            assert.equal(Object.getPrototypeOf(c.error),fresh.SyntaxError.prototype,path);
            assert.equal(c.error.constructor,fresh.SyntaxError,path);
          }
          assert.equal(calls[2].result,value,path);
        }
      };
    });
  };
}

export const smStrictPrologue=makeObserver(select(cases,"smStrictPrologue"),install);
export const smStrictPrologueSloppy=makeObserver(select(cases,"smStrictPrologueSloppy"),install);
