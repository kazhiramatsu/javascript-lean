// The control queries inspect these services' English locale data.
// A fresh instrumented script must subsequently perform exactly the
// predicted constructor and readback sequence.
import assert from "node:assert/strict";

const prefix="test/intl402/";
const files=new Map([
  ["DateTimeFormat/prototype/resolvedOptions/resolved-numbering-system-unicode-extensions-and-options.js", "8605128b4b3315e302c153c02864ff7b963ccbba011cd2ab095e91b7ca2c16b7"],
  ["DurationFormat/prototype/resolvedOptions/resolved-numbering-system-unicode-extensions-and-options.js", "dee6f5b767a3890c93b2b988e9806bf1f4ad43f74827fb370bf552b8033148a7"],
  ["NumberFormat/prototype/resolvedOptions/resolved-numbering-system-unicode-extensions-and-options.js", "76404d83cf394d06b0f675c51d381842daf9f95296f33dc9cc42a4c4f265b843"],
  ["RelativeTimeFormat/constructor/constructor/options-numberingSystem-valid.js", "c7af88c4c15567d9147dfdce7fe439b116748e1b3d82e34140dc1f4460890f23"],
  ["RelativeTimeFormat/prototype/format/en-us-numbering-systems.js", "8b5e70ecee14ddf5fd7b2f12ae1dee92da271e4e4475f78d1fc3468e434ee9c8"],
  ["RelativeTimeFormat/prototype/resolvedOptions/resolved-numbering-system-unicode-extensions-and-options.js", "29ff821adfa78d8b345f0c5fc4baed0b156ef21285d08cdfca51b31af7142278"],
]);
const unassigned=["abc","abcd","abcde","abcdef","abcdefg","abcdefgh","12345678","1234abcd","1234abcd-abc123"];
const matrix=[
  ["en-u-nu-arab","invalid","en-u-nu-arab","arab"],
  ["en-u-nu-invalid","invalid2","en","latn"],
  ["en-u-nu-latn","arab","en","arab"],
  ["en-u-nu-arab","arab","en-u-nu-arab","arab"]
];
const controls=[
  ["en-US","latn"], ["en-US-u-nu-arab","arab"],
  ["en-US-u-nu-deva","deva"], ["en-US-u-nu-hanidec","hanidec"]
];
function plan(path) {
  assert.ok(path.startsWith(prefix),path);
  const key=path.slice(prefix.length);
  assert.ok(files.has(key),path);
  const service=key.split("/")[0];
  const special=key.endsWith("/options-numberingSystem-valid.js");
  const format=key.endsWith("/en-us-numbering-systems.js");
  return {service,special,format,hash:files.get(key),path};
}

export const numeralSite = path => path.startsWith(prefix) && files.has(path.slice(prefix.length));

export function numeralMetadata(row,profile="intlNumeral") {
  const p=plan(row.path);
  assert.equal(profile,"intlNumeral",p.path);
  assert.equal(row.sha256,p.hash,p.path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],p.special?["Intl.RelativeTimeFormat"]:[],[],
      ["assert.js","sta.js"],["sloppy","strict"]],p.path);
}

function defaults(ctor,tag,system,path) {
  const r=new ctor(tag).resolvedOptions();
  assert.equal(r.locale,tag,path);
  assert.equal(r.numberingSystem,system,path);
}

export function preflightIntlNumeral(ctx,path) {
  const p=plan(path), ctor=ctx.Intl[p.service];
  assert.equal(typeof ctor,"function",path);
  if (p.format) {
    for (const [tag,nu] of controls) {
      defaults(ctor,tag,nu,path);
      defaults(ctx.Intl.NumberFormat,tag,nu,path);
    }
    return controls.length;
  }
  defaults(ctor,"en","latn",path);
  if (!p.special) {
    defaults(ctor,"en-u-nu-arab","arab",path);
    defaults(ctor,"en-u-nu-latn","latn",path);
  }
  const misses=p.special?unassigned:["invalid","invalid2"];
  for (const word of misses)
    assert.equal(new ctor("en",{numberingSystem:word}).resolvedOptions().numberingSystem,"latn",path);
  return p.special?misses.length:matrix.length;
}

function expectOptions(ctx,p,C,proto,script) {
  const {path}=p, roster=p.special?unassigned.map(nu=>["en",nu,"en","latn"]):matrix;
  const ro=Object.getOwnPropertyDescriptor(proto,"resolvedOptions");
  let i=0, pending;
  const seen=new Set();
  const constructor=new Proxy(C.value,{
    construct(fn,args,target) {
      assert.equal(target,constructor,path);
      assert.equal(pending,undefined,path);
      assert.ok(i<roster.length,path);
      const [tag,nu]=roster[i];
      assert.equal(args.length,2,path);
      assert.equal(args[0],tag,path);
      assert.deepEqual({...args[1]},{numberingSystem:nu},path);
      pending=Reflect.construct(fn,args,fn);
      return pending;
    }
  });
  const read=new Proxy(ro.value,{
    apply(fn,self,args) {
      assert.equal(args.length,0,path);
      assert.ok(pending && self===pending,path);
      const obj=Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(obj),ctx.Object.prototype,path);
      assert.ok(!seen.has(obj),path);
      seen.add(obj);
      const [, ,locale,system]=roster[i++];
      assert.equal(obj.locale,locale,path);
      assert.equal(obj.numberingSystem,system,path);
      pending=undefined;
      return obj;
    }
  });
  try {
    Object.defineProperty(ctx.Intl,p.service,{...C,value:constructor});
    Object.defineProperty(proto,"resolvedOptions",{...ro,value:read});
    assert.equal(script.runInContext(ctx,{timeout:1800}),undefined,path);
    assert.equal(pending,undefined,path);
    return i;
  } finally {
    Object.defineProperty(proto,"resolvedOptions",ro);
    Object.defineProperty(ctx.Intl,p.service,C);
  }
}

function expectFormat(ctx,p,C,proto,script) {
  const {path}=p, N=Object.getOwnPropertyDescriptor(ctx.Intl,"NumberFormat");
  const original=Object.getOwnPropertyDescriptor(proto,"format");
  const numbers=N.value.prototype, get=Object.getOwnPropertyDescriptor(numbers,"format");
  const marker=1234567890;
  let i=0, list, first, second, sentence;
  const texts=new Set();
  const rel=new Proxy(C.value,{
    construct(fn,args,target) {
      assert.equal(target,rel,path);
      assert.ok(i<controls.length && !list && !first && !second,path);
      assert.equal(args.length,2,path);
      assert.equal(Object.getPrototypeOf(args[0]),ctx.Array.prototype,path);
      assert.deepEqual(Array.from(args[0]),[controls[i][0]],path);
      assert.deepEqual({...args[1]},{style:"short"},path);
      list=args[0];
      first=Reflect.construct(fn,args,fn);
      return first;
    }
  });
  const phrase=new Proxy(original.value,{
    apply(fn,self,args) {
      assert.ok(first && self===first && sentence===undefined,path);
      assert.deepEqual(Array.from(args),[marker,"seconds"],path);
      assert.equal(self.resolvedOptions().numberingSystem,controls[i][1],path);
      sentence=Reflect.apply(fn,self,args);
      return sentence;
    }
  });
  const nf=new Proxy(N.value,{
    construct(fn,args,target) {
      assert.equal(target,nf,path);
      assert.ok(typeof sentence==="string" && !second,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],list,path);
      second=Reflect.construct(fn,args,fn);
      return second;
    }
  });
  const formatted=new Proxy(get.get,{
    apply(fn,self,args) {
      assert.ok(second && self===second,path);
      assert.equal(args.length,0,path);
      assert.equal(self.resolvedOptions().numberingSystem,controls[i][1],path);
      const bound=Reflect.apply(fn,self,args);
      return new Proxy(bound,{
        apply(f,receiver,values) {
          assert.deepEqual(Array.from(values),[marker],path);
          const answer=Reflect.apply(f,receiver,values);
          assert.ok(answer.length>0 && sentence.includes(answer),path);
          texts.add(answer);
          list=first=second=sentence=undefined;
          i++;
          return answer;
        }
      });
    }
  });
  try {
    Object.defineProperty(ctx.Intl,p.service,{...C,value:rel});
    Object.defineProperty(ctx.Intl,"NumberFormat",{...N,value:nf});
    Object.defineProperty(proto,"format",{...original,value:phrase});
    Object.defineProperty(numbers,"format",{...get,get:formatted});
    assert.equal(script.runInContext(ctx,{timeout:1800}),undefined,path);
    assert.equal(texts.size,controls.length,path);
    assert.equal(list,undefined,path);
    return i;
  } finally {
    Object.defineProperty(numbers,"format",get);
    Object.defineProperty(proto,"format",original);
    Object.defineProperty(ctx.Intl,"NumberFormat",N);
    Object.defineProperty(ctx.Intl,p.service,C);
  }
}

export function traceIntlNumeral(ctx,script,path) {
  const p=plan(path), count=preflightIntlNumeral(ctx,path);
  const C=Object.getOwnPropertyDescriptor(ctx.Intl,p.service);
  const observed=(p.format?expectFormat:expectOptions)(ctx,p,C,C.value.prototype,script);
  assert.equal(observed,count,path);
  return observed;
}
