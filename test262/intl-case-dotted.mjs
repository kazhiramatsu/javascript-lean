import assert from "node:assert/strict";
import { hookNumberUnit } from "./intl-number-unit.mjs";
import { softDottedPoints, intlCaseReference } from "./intl-case.mjs";

const paths=new Map([
  ["test/intl402/String/prototype/toLocaleUpperCase/special_casing_Lithuanian.js","ff85b8527265149ca2705416f99350d77ab9c67072202cb5bd1f6ef8c87bb1ec"]
]);

export const intlCaseDottedSite=path=>paths.has(path);
export const intlCaseDottedProfile=path=>paths.has(path)?"intlCaseDotted":undefined;
export function intlCaseDottedMetadata(row,profile) {
  const {path}=row;
  assert.ok(paths.has(path),path);
  assert.equal(profile,"intlCaseDotted",path);
  assert.equal(row.sha256,paths.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

// This fixture lists 46 members. Unicode 17 assigns the property to 50.
function inputs(path) {
  const table=softDottedPoints();
  for(const cp of [0x1df1a,0x1e04c,0x1e04d,0x1e068]) assert.ok(table.delete(cp),path);
  assert.equal(table.size,46,path);
  return Array.from(table).sort((a,b)=>a-b).map(x=>String.fromCodePoint(x));
}

function plan(path) {
  assert.ok(paths.has(path),path);
  const chars=inputs(path),events=[];
  function method(key,self,args,result) {
    events.push({key,self,args,result});
    return result;
  }
  function up(s,tag) {
    return method("toLocaleUpperCase",s,[tag],intlCaseReference(tag,"upper",s));
  }
  function check(result,expected,detail) {
    assert.equal(result,expected,path);
    events.push({key:"sameValue",result,expected,detail});
  }
  function hex(n) {
    const raw=method("toString",n,[16],n.toString(16));
    const s=method("toUpperCase",raw,[],raw.toUpperCase());
    return method("slice","0000",[s.length],"0000".slice(s.length))+s;
  }
  function info(c) {
    const unit=i=>method("charCodeAt",c,[i],c.charCodeAt(i));
    const h=unit(0);
    if(c.length===1) return "U+"+hex(h);
    const l=unit(1);
    return "U+"+hex(c.codePointAt(0))+" = "+hex(h)+" "+hex(l);
  }
  for(const s of ["I\u0307","J\u0307"]) check(up(s,"lt"),s);
  check(chars.length,46);
  for(const gap of ["","\u0323","\u{101fd}"]) {
    for(const c of chars) check(up(c+gap+"\u0307","lt"),up(c,"und")+gap,info(c));
  }
  return {chars,events};
}

export function preflightIntlCaseDotted(ctx,path) {
  const {events}=plan(path);
  let checked=0;
  for(const e of events) {
    if(e.key==="toLocaleUpperCase") {
      assert.equal(Reflect.apply(ctx.String.prototype[e.key],e.self,e.args),e.result,
        path+" "+e.self+" "+e.args[0]);
    } else if(e.key==="sameValue") checked++;
  }
  assert.equal(checked,141,path);
  return checked;
}

export function traceIntlCaseDotted(ctx,script,path) {
  const {chars,events}=plan(path),undo=[];
  let cursor=0,checked=0;
  try {
    for(const key of ["toLocaleUpperCase","toString","toUpperCase","slice","charCodeAt"]) {
      const proto=key==="toString"?ctx.Number.prototype:ctx.String.prototype;
      hookNumberUnit(undo,proto,key,{apply(fn,self,args) {
        const e=events[cursor++];
        assert.equal(e.key,key,path+" at "+cursor);
        assert.equal(self,e.self,path);
        assert.deepEqual(Array.from(args),e.args,path);
        const value=Reflect.apply(fn,self,args);
        assert.equal(value,e.result,path);
        return value;
      }},path);
    }
    hookNumberUnit(undo,ctx.assert,"sameValue",{apply(fn,self,args) {
      const e=events[cursor++];
      assert.equal(e.key,"sameValue",path+" at "+cursor);
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],e.result,path);
      assert.equal(args[1],e.expected,path);
      assert.equal(typeof args[2],"string",path);
      if(e.detail) assert.ok(args[2].includes("("+e.detail+")"),path);
      if(checked===2) assert.deepEqual(Array.from(ctx.softDotted),chars,path);
      const value=Reflect.apply(fn,self,args);
      checked++;
      return value;
    }},path);
    assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
    assert.equal(cursor,events.length,path);
    assert.equal(checked,141,path);
    assert.equal(ctx.i,46,path);
    assert.deepEqual(Array.from(ctx.softDotted),chars,path);
    return checked;
  } finally {
    for(const restore of undo) restore();
  }
}
