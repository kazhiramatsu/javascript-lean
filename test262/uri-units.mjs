import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, select, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/decodeURI/S15.1.3.1_A2.1_T1.js",{"sha256":"30997693d9f9d14464364682750aad9e022271100fceab29d7cf60f2da7dde97","kind":"raw","probes":65535,"profile":"uriUnitsRaw","name":"decodeURI"}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A2.1_T1.js",{"sha256":"b019530ca72cbfeab7e90fb15295a1b3a437f83550e29ddeed9a5969185a6ce4","kind":"raw","probes":65535,"profile":"uriUnitsRaw","name":"decodeURIComponent"}],
  ["test/built-ins/encodeURI/S15.1.3.3_A3.1_T1.js",{"sha256":"59124fb6473e5b6dca78dfcd3e15e7225607c2e56f1eef2d77836b94977835a2","kind":"same","probes":10,"profile":"uriUnits","name":"encodeURI","source":"uriReserved","values":[";","/","?",":","@","&","=","+","$",","]}],
  ["test/built-ins/encodeURI/S15.1.3.3_A3.2_T1.js",{"sha256":"2b07aba5dd917acc3a4acefe581b7fa590fc0a152bd8624273d19e7b99f64c66","kind":"same","probes":52,"profile":"uriUnits","name":"encodeURI","source":"uriAlpha","values":["A","B","C","D","E","F","G","H","I","J","K","L","M","N","O","P","Q","R","S","T","U","V","W","X","Y","Z","a","b","c","d","e","f","g","h","i","j","k","l","m","n","o","p","q","r","s","t","u","v","w","x","y","z"]}],
  ["test/built-ins/encodeURI/S15.1.3.3_A3.2_T2.js",{"sha256":"781744fec73ce1775445af7355d3422534ad43386847e9fc9a345d8dc2aad383","kind":"same","probes":10,"profile":"uriUnits","name":"encodeURI","source":"DecimalDigit","values":["0","1","2","3","4","5","6","7","8","9"]}],
  ["test/built-ins/encodeURI/S15.1.3.3_A3.2_T3.js",{"sha256":"a581747988de3c40e07de620797eafc240d94d659e64c77ca0443f5f32a49647","kind":"same","probes":9,"profile":"uriUnits","name":"encodeURI","source":"uriMark","values":["-","_",".","!","~","*","'","(",")"]}],
  ["test/built-ins/encodeURIComponent/S15.1.3.4_A3.1_T1.js",{"sha256":"7d4999ae9adeb42dc3df6af84d3efb66b44bf05eb81f9a862f4cac71b4ce0a2f","kind":"compare","probes":10,"profile":"uriUnits","name":"encodeURIComponent","source":"uriReserved_","values":[";","/","?",":","@","&","=","+","$",","],"outputs":["%3B","%2F","%3F","%3A","%40","%26","%3D","%2B","%24","%2C"]}],
  ["test/built-ins/encodeURIComponent/S15.1.3.4_A3.2_T1.js",{"sha256":"ed52aae1d97ff9bf50bcf96099083ff2c5f7d1817f951a9ed296287c657cb3c2","kind":"same","probes":52,"profile":"uriUnits","name":"encodeURIComponent","source":"uriAlpha","values":["A","B","C","D","E","F","G","H","I","J","K","L","M","N","O","P","Q","R","S","T","U","V","W","X","Y","Z","a","b","c","d","e","f","g","h","i","j","k","l","m","n","o","p","q","r","s","t","u","v","w","x","y","z"]}],
  ["test/built-ins/encodeURIComponent/S15.1.3.4_A3.2_T2.js",{"sha256":"642b028ca919c9dc237f4bab2a0b78ef796eabd92adb42882355a7b98876ea76","kind":"same","probes":10,"profile":"uriUnits","name":"encodeURIComponent","source":"DecimalDigit","values":["0","1","2","3","4","5","6","7","8","9"]}],
  ["test/built-ins/encodeURIComponent/S15.1.3.4_A3.2_T3.js",{"sha256":"a4259c2b2cd6a22003c264f75c9cd7b3ae594463786aee5d6544df6ddb3968c5","kind":"same","probes":9,"profile":"uriUnits","name":"encodeURIComponent","source":"uriMark","values":["-","_",".","!","~","*","'","(",")"]}],
]);

const core = "uriUnits", property = core+"Raw";
const guards = new Map([core,property].map(profile => {
  const helpers = new Map(scripts), includes=[];
  if (profile === property) {
    includes.push("decimalToHexString.js");
    helpers.set("decimalToHexString.js","bc8786436987220b53cbc28443697f1fb61d5818fbf4f0741fd80a736d1d4ff5");
  }
  const rows = select(cases,profile);
  const profiles = new Map([[profile,{includes,scriptTimeoutMs:profile===property?5000:1000,modes:["sloppy","strict"],flags:[]}]]);
  return [profile,pinned(rows,profiles,helpers)];
}));

export function verifyEval(row,profile,harness) {
  return guards.get(profile)?.verifyEval(row,profile,harness) ?? false;
}

export function permitsEval(row,profile) {
  return guards.get(profile)?.permitsEval(row,profile) ?? false;
}

function track(holder,key,apply) {
  const d=Object.getOwnPropertyDescriptor(holder,key);
  assert.equal(typeof d?.value,"function");
  Object.defineProperty(holder,key,{...d,value:new Proxy(d.value,{apply})});
}

function capture(ctx,path,{name,kind,source,values,outputs,probes},instrument) {
  const raw=kind==="raw";
  let calls=0,units=0;
  if(instrument) {
    if(raw) {
      track(ctx,"decimalToHexString",()=>assert.fail(path+": diagnostic reached"));
      track(ctx.String,"fromCharCode",(fn,self,args)=>{
        assert.equal(units,calls,path);
        const u=units<37?units:units+1;
        assert.equal(ctx.indexI,u,path);
        assert.equal(args.length,1,path);
        assert.equal(args[0],u,path);
        const s=Reflect.apply(fn,self,args);
        assert.equal(s.length,1,path);
        assert.equal(s.charCodeAt(0),u,path);
        units++;
        return s;
      });
    }
    track(ctx,name,(fn,self,args)=>{
      assert.ok(calls<probes,path);
      assert.equal(args.length,1,path);
      const input=raw?String.fromCharCode(calls<37?calls:calls+1):values[calls];
      assert.equal(ctx.str,input,path);
      assert.equal(args[0],input,path);
      if(raw) assert.equal(units,calls+1,path);
      else assert.equal(ctx.indexC,calls,path);
      const got=Reflect.apply(fn,self,args);
      assert.equal(got,outputs?outputs[calls]:input,path);
      calls++;
      return got;
    });
  }
  return result=>{
    assert.equal(result,undefined,path);
    if(raw) {
      assert.equal(ctx.indexI,65536,path);
      assert.equal(ctx.str,"\uffff",path);
      assert.equal(ctx.differs,false,path);
    } else {
      assert.equal(ctx.indexC,probes,path);
      assert.equal(ctx.str,values.at(-1),path);
      assert.deepEqual([...ctx[source]],values,path);
      if(outputs) assert.deepEqual([...ctx.uriReserved],outputs,path);
    }
    if(instrument) {
      assert.equal(calls,probes,path);
      assert.equal(units,raw?probes:0,path);
    }
  };
}
function monitor(ctx,row,mode,spec,source) {
  const guard = guards.get(spec.profile);
  guard.requireSource(row,spec,source);
  const finish = capture(ctx,row.path,spec,false);
  return result => {
    finish(result);
    guard.trace(row,mode,spec,source,other => capture(other,row.path,spec,true));
  };
}

export const uriUnits = makeObserver(select(cases,core),monitor);
export const uriUnitsRaw = makeObserver(select(cases,property),monitor);
