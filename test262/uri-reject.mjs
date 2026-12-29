import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/decodeURI/S15.1.3.1_A1.13_T1.js",{"sha256":"acd3c98924253113f4742d387a2c920e3b50637cdc3b73eea42fe94e5e38ce4f","kind":"pair","probes":4096,"profile":"uriReject","name":"decodeURI","lo":192,"hi":223,"col":0,"count":128,"before":0,"suffix":""}],
  ["test/built-ins/decodeURI/S15.1.3.1_A1.13_T2.js",{"sha256":"6aabe7248f45db6c644583b69c3a98fdbf10102d0ede200f7892b62481a0bdc0","kind":"pair","probes":2048,"profile":"uriReject","name":"decodeURI","lo":192,"hi":223,"col":192,"count":64,"before":0,"suffix":""}],
  ["test/built-ins/decodeURI/S15.1.3.1_A1.14_T1.js",{"sha256":"eb746c0067ab73cb7fda41207256cf342019601b660cd312a3e55ccc5aa729ce","kind":"pair","probes":2048,"profile":"uriReject","name":"decodeURI","lo":224,"hi":239,"col":0,"count":128,"before":0,"suffix":"%A0"}],
  ["test/built-ins/decodeURI/S15.1.3.1_A1.14_T2.js",{"sha256":"369106657c694b3761092090f5c68326264b8fb0ffb7505940b43962231a6208","kind":"pair","probes":2048,"profile":"uriReject","name":"decodeURI","lo":224,"hi":239,"col":0,"count":128,"before":1,"suffix":""}],
  ["test/built-ins/decodeURI/S15.1.3.1_A1.14_T3.js",{"sha256":"89dc4bd7edf1baefda9b726a9b64df97ca1c00690a4df23a2866a6ea82be6cf8","kind":"pair","probes":1024,"profile":"uriReject","name":"decodeURI","lo":224,"hi":239,"col":192,"count":64,"before":0,"suffix":"%A0"}],
  ["test/built-ins/decodeURI/S15.1.3.1_A1.14_T4.js",{"sha256":"108331dc4adf27779c48e3ddddf39ce5754acc08379c6ed5fb6dda486914b484","kind":"pair","probes":1024,"profile":"uriReject","name":"decodeURI","lo":224,"hi":239,"col":192,"count":64,"before":1,"suffix":""}],
  ["test/built-ins/decodeURI/S15.1.3.1_A1.15_T1.js",{"sha256":"1ee947ffb41f459ed4abffc533fdc6515eaebad9a38b1132a271779481c8a6b0","kind":"pair","probes":1024,"profile":"uriReject","name":"decodeURI","lo":240,"hi":247,"col":0,"count":128,"before":0,"suffix":"%A0%A0"}],
  ["test/built-ins/decodeURI/S15.1.3.1_A1.15_T2.js",{"sha256":"445efc9e0c640fe9600ed077b0e183e13c527a11707c7edce80af4215a62569a","kind":"pair","probes":1024,"profile":"uriReject","name":"decodeURI","lo":240,"hi":247,"col":0,"count":128,"before":1,"suffix":"%A0"}],
  ["test/built-ins/decodeURI/S15.1.3.1_A1.15_T3.js",{"sha256":"94e11ddbde414b76fef8c02c3c416e56d779f2800e39130214e9c7dab3dcf9a2","kind":"pair","probes":1024,"profile":"uriReject","name":"decodeURI","lo":240,"hi":247,"col":0,"count":128,"before":2,"suffix":""}],
  ["test/built-ins/decodeURI/S15.1.3.1_A1.15_T4.js",{"sha256":"2926efd223cbcb30d008c8859aa95375cf83134c0da25a08ba8bb1d6252d3987","kind":"pair","probes":512,"profile":"uriReject","name":"decodeURI","lo":240,"hi":247,"col":192,"count":64,"before":0,"suffix":"%A0%A0"}],
  ["test/built-ins/decodeURI/S15.1.3.1_A1.15_T5.js",{"sha256":"a75643badbe27c0da75ccd52f5de22eee785fc7efcbb7aeb0e6bb477e8729178","kind":"pair","probes":512,"profile":"uriReject","name":"decodeURI","lo":240,"hi":247,"col":192,"count":64,"before":1,"suffix":"%A0"}],
  ["test/built-ins/decodeURI/S15.1.3.1_A1.15_T6.js",{"sha256":"8dc57ed5c16950534834c1b860eb09820dc42a75bf2644258f2717a3ca6a62ab","kind":"pair","probes":512,"profile":"uriReject","name":"decodeURI","lo":240,"hi":247,"col":192,"count":64,"before":2,"suffix":""}],
  ["test/built-ins/decodeURI/S15.1.3.1_A1.3_T1.js",{"sha256":"59b9e5c0b7269a3d4a2f079761f8f1f639d576f6ca85231f7e00a3dc0f2d2a3f","kind":"one","probes":64,"profile":"uriReject","name":"decodeURI","lo":128,"hi":191,"col":0,"count":1,"before":0,"suffix":""}],
  ["test/built-ins/decodeURI/S15.1.3.1_A1.3_T2.js",{"sha256":"170fc89d6645e2b977da4d1e6a2e3a0b4022bbb0a1fde53f51fdef610137ed25","kind":"one","probes":8,"profile":"uriReject","name":"decodeURI","lo":248,"hi":255,"col":0,"count":1,"before":0,"suffix":""}],
  ["test/built-ins/decodeURI/S15.1.3.1_A1.4_T1.js",{"sha256":"e31c09f05e5274f0aa3685d4ba16f2a89ad92084427b70a6897eea76e856695b","kind":"short","probes":96,"profile":"uriReject","name":"decodeURI","lo":192,"hi":223,"col":0,"count":3,"before":0,"suffix":""}],
  ["test/built-ins/decodeURI/S15.1.3.1_A1.5_T1.js",{"sha256":"2a5dae9ec01238c382204752e3e4e4ef0af79e3ad712cae6da958fbeeda5bd28","kind":"short","probes":96,"profile":"uriReject","name":"decodeURI","lo":224,"hi":239,"col":0,"count":6,"before":0,"suffix":""}],
  ["test/built-ins/decodeURI/S15.1.3.1_A1.6_T1.js",{"sha256":"0344a9550a1cd4c8e42d669dbfd95f459c87691828e04b852ced6741a2f353a8","kind":"short","probes":72,"profile":"uriReject","name":"decodeURI","lo":240,"hi":247,"col":0,"count":9,"before":0,"suffix":""}],
  ["test/built-ins/decodeURI/S15.1.3.1_A1.7_T1.js",{"sha256":"e12b9394b1613a00d797a3beadd0da35c23277d35438b532b01b63b6e938d6b5","kind":"one","probes":32,"profile":"uriReject","name":"decodeURI","lo":192,"hi":223,"col":0,"count":1,"before":0,"suffix":"111"}],
  ["test/built-ins/decodeURI/S15.1.3.1_A1.8_T1.js",{"sha256":"0ab41b1c290485c9b927a702de0721095f45d8bedaadb5c3eccf5b3979979695","kind":"one","probes":16,"profile":"uriReject","name":"decodeURI","lo":224,"hi":239,"col":0,"count":1,"before":0,"suffix":"111%A0"}],
  ["test/built-ins/decodeURI/S15.1.3.1_A1.8_T2.js",{"sha256":"4cc2a151c889dc53742cc0ce2855f8140c5b54b343769f972a659a9c2f6306ac","kind":"one","probes":16,"profile":"uriReject","name":"decodeURI","lo":224,"hi":239,"col":0,"count":1,"before":0,"suffix":"%A0111"}],
  ["test/built-ins/decodeURI/S15.1.3.1_A1.9_T1.js",{"sha256":"041d8c6b62624ecdbec25a656635a360a5f7af1bd97b7a696532e9319e165095","kind":"one","probes":8,"profile":"uriReject","name":"decodeURI","lo":240,"hi":247,"col":0,"count":1,"before":0,"suffix":"111%A0%A0"}],
  ["test/built-ins/decodeURI/S15.1.3.1_A1.9_T2.js",{"sha256":"5bdef113e2ca60053c9fd37cfed0f750103bad388f06b8c9a87ec9dded9a7836","kind":"one","probes":8,"profile":"uriReject","name":"decodeURI","lo":240,"hi":247,"col":0,"count":1,"before":0,"suffix":"%A0111%A0"}],
  ["test/built-ins/decodeURI/S15.1.3.1_A1.9_T3.js",{"sha256":"8a216fd780d1530a7a062c5427fde53946af2552d22d5fd45da3b08746296376","kind":"one","probes":8,"profile":"uriReject","name":"decodeURI","lo":240,"hi":247,"col":0,"count":1,"before":0,"suffix":"%A0%A0111"}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A1.13_T1.js",{"sha256":"88d14371ca0d2b438e104d9aeff95de6bbd97f10c124b55e534407963260198e","kind":"pair","probes":4096,"profile":"uriReject","name":"decodeURIComponent","lo":192,"hi":223,"col":0,"count":128,"before":0,"suffix":""}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A1.13_T2.js",{"sha256":"1ead9b0117d31ab118c9e3010d085f3b2a19b8da6a2b0e4b73c2ef262c3a995b","kind":"pair","probes":2048,"profile":"uriReject","name":"decodeURIComponent","lo":192,"hi":223,"col":192,"count":64,"before":0,"suffix":""}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A1.14_T1.js",{"sha256":"25fc54e19046705bb3c46d57bd695ebd0caaa2bfe0fa37bfdaead37b00159d08","kind":"pair","probes":2048,"profile":"uriReject","name":"decodeURIComponent","lo":224,"hi":239,"col":0,"count":128,"before":0,"suffix":"%A0"}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A1.14_T2.js",{"sha256":"302fae178d979d8c04b775f5cda25d892d1fd5956148a28e9af1751446950995","kind":"pair","probes":2048,"profile":"uriReject","name":"decodeURIComponent","lo":224,"hi":239,"col":0,"count":128,"before":1,"suffix":""}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A1.14_T3.js",{"sha256":"95ffeaed2ecbb120fa30e083e7e644ef6efcffedbe0065a214cf5e2cfdcf5808","kind":"pair","probes":1024,"profile":"uriReject","name":"decodeURIComponent","lo":224,"hi":239,"col":192,"count":64,"before":0,"suffix":"%A0"}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A1.14_T4.js",{"sha256":"5c0c0b509c622af8d2d8ace67c3a50fbba06d15e92fe21027b3f40d93178b280","kind":"pair","probes":1024,"profile":"uriReject","name":"decodeURIComponent","lo":224,"hi":239,"col":192,"count":64,"before":1,"suffix":""}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A1.15_T1.js",{"sha256":"a18dd6620673cf56e96b688299dd79e3e5d1e263f982d6d3bbcb6f6bd7f9c86c","kind":"pair","probes":1024,"profile":"uriReject","name":"decodeURIComponent","lo":240,"hi":247,"col":0,"count":128,"before":0,"suffix":"%A0%A0"}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A1.15_T2.js",{"sha256":"1e46c0f8ab97765dfa3a01f557bd682bd8694db915fa6452605e458acadc1bdc","kind":"pair","probes":1024,"profile":"uriReject","name":"decodeURIComponent","lo":240,"hi":247,"col":0,"count":128,"before":1,"suffix":"%A0"}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A1.15_T3.js",{"sha256":"8bf182a892de341d427b45fdcc5a59c9b806284fce5dd89d2c85aa4c46226b00","kind":"pair","probes":1024,"profile":"uriReject","name":"decodeURIComponent","lo":240,"hi":247,"col":0,"count":128,"before":2,"suffix":""}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A1.15_T4.js",{"sha256":"abba178bc6745338eaf8d94a16e702dda50551a70353658319d4ab310b74b01f","kind":"pair","probes":512,"profile":"uriReject","name":"decodeURIComponent","lo":240,"hi":247,"col":192,"count":64,"before":0,"suffix":"%A0%A0"}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A1.15_T5.js",{"sha256":"61e53b6d8168567743b00fc3ed486dc1d81cc1babd84a53a7c28232d30dcae7a","kind":"pair","probes":512,"profile":"uriReject","name":"decodeURIComponent","lo":240,"hi":247,"col":192,"count":64,"before":1,"suffix":"%A0"}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A1.15_T6.js",{"sha256":"0c08f981986523ae08377eb8266f748c2e2f212db5efe1018e2618403ac3d185","kind":"pair","probes":512,"profile":"uriReject","name":"decodeURIComponent","lo":240,"hi":247,"col":192,"count":64,"before":2,"suffix":""}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A1.3_T1.js",{"sha256":"f708b08f7fa10a4c8f33ccb87f357eb208b736ed28bd5d5043d9bf5e25d14086","kind":"one","probes":64,"profile":"uriReject","name":"decodeURIComponent","lo":128,"hi":191,"col":0,"count":1,"before":0,"suffix":""}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A1.3_T2.js",{"sha256":"04494605e266b70964b6fe224dd026fe934c21adfe933a4e5a03668cdc46714a","kind":"one","probes":8,"profile":"uriReject","name":"decodeURIComponent","lo":248,"hi":255,"col":0,"count":1,"before":0,"suffix":""}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A1.4_T1.js",{"sha256":"6f257f8fa3064064ee7c52b4aa64ddd4ac4ca7c5651ce7ab372c8ced5b32b5b0","kind":"short","probes":96,"profile":"uriReject","name":"decodeURIComponent","lo":192,"hi":223,"col":0,"count":3,"before":0,"suffix":""}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A1.5_T1.js",{"sha256":"a782872c8526d9ec57bd45cd086a88222ae44a2df7daee80288c47ea4709f41f","kind":"short","probes":96,"profile":"uriReject","name":"decodeURIComponent","lo":224,"hi":239,"col":0,"count":6,"before":0,"suffix":""}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A1.6_T1.js",{"sha256":"dfbc266df64ed9d7baee68d821ef205d037775115b64ccea715676d60b5a044f","kind":"short","probes":72,"profile":"uriReject","name":"decodeURIComponent","lo":240,"hi":247,"col":0,"count":9,"before":0,"suffix":""}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A1.7_T1.js",{"sha256":"6fca6aff977d316b67bfe31ebd6d8c27eb4264b7b6ffd3369d5df37d5364e1b2","kind":"one","probes":32,"profile":"uriReject","name":"decodeURIComponent","lo":192,"hi":223,"col":0,"count":1,"before":0,"suffix":"111"}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A1.8_T1.js",{"sha256":"04362ead14cb6207688df9d930f404eb3d5e7909d6f41f9db75c320400645eb6","kind":"one","probes":16,"profile":"uriReject","name":"decodeURIComponent","lo":224,"hi":239,"col":0,"count":1,"before":0,"suffix":"111%A0"}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A1.8_T2.js",{"sha256":"3339eced85e1412331a3b75ec795dd9e2651830979c5d2488bab06c003b59f58","kind":"one","probes":16,"profile":"uriReject","name":"decodeURIComponent","lo":224,"hi":239,"col":0,"count":1,"before":0,"suffix":"%A0111"}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A1.9_T1.js",{"sha256":"a30e1cd8042ae15bf7c2f0a717f4fbd74ba01f6cf95ef38f9c39836eac4f0812","kind":"one","probes":8,"profile":"uriReject","name":"decodeURIComponent","lo":240,"hi":247,"col":0,"count":1,"before":0,"suffix":"111%A0%A0"}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A1.9_T2.js",{"sha256":"2beed9a420e3a10533e311361b4483236cc49461af234faba37cffea75c2e11f","kind":"one","probes":8,"profile":"uriReject","name":"decodeURIComponent","lo":240,"hi":247,"col":0,"count":1,"before":0,"suffix":"%A0111%A0"}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A1.9_T3.js",{"sha256":"e859d7ed2e48384c5cf44da4170fabc9028b14fb30b81ab3585ae093620f8667","kind":"one","probes":8,"profile":"uriReject","name":"decodeURIComponent","lo":240,"hi":247,"col":0,"count":1,"before":0,"suffix":"%A0%A0111"}],
]);

const profile = "uriReject";
const extra = "decimalToHexString.js";
const helpers = new Map([...scripts,[extra,"bc8786436987220b53cbc28443697f1fb61d5818fbf4f0741fd80a736d1d4ff5"]]);
const gate = pinned(cases,new Map([[profile,{scriptTimeoutMs:5000,includes:[extra],modes:["sloppy","strict"],flags:[]}]]),helpers);
export const { verifyEval, permitsEval } = gate;

function track(holder,key,apply) {
  const d=Object.getOwnPropertyDescriptor(holder,key);
  assert.equal(typeof d?.value,"function");
  Object.defineProperty(holder,key,{...d,value:new Proxy(d.value,{apply})});
}

function errors(ctx,path,fn,self,args,seen) {
  try {
    Reflect.apply(fn,self,args);
  } catch(e) {
    assert.equal(Object.getPrototypeOf(e),ctx.URIError.prototype,path);
    assert.ok(e instanceof ctx.URIError,path);
    assert.ok(!seen.has(e),path);
    seen.add(e);
    throw e;
  }
  assert.fail(path+": expected an abrupt URIError completion");
}

const pct=n=>"%"+n.toString(16).toUpperCase().padStart(2,"0");

function capture(ctx,path,{kind,name,lo,hi,col,count,before,suffix,probes},instrument) {
  const pair=kind==="pair",short=kind==="short";
  const seen=new Set();
  let reads=0,generated=0;
  const row=()=>lo+Math.floor(reads/count);
  const column=()=>col+reads%count;
  const helperCount=()=>reads+(pair?Math.ceil(reads/count):0);
  if (instrument) {
    track(ctx,"decimalToHexString",()=>assert.fail(path+": error reporter executed"));
    track(ctx,"decimalToPercentHexString",(fn,self,args)=>{
      assert.ok(reads<probes,path);
      const first=pair && reads%count===0 && generated===helperCount();
      const b=pair && !first?column():row();
      assert.equal(ctx.count,row()-lo+1,path);
      assert.equal(pair?ctx.indexB:ctx.index,row(),path);
      if (pair && !first) assert.equal(ctx.indexC,column(),path);
      if (short) assert.equal(ctx.len,column(),path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],b,path);
      const out=Reflect.apply(fn,self,args);
      assert.equal(out,pct(b),path);
      generated++;
      return out;
    });
    track(ctx,name,(fn,self,args)=>{
      assert.ok(reads<probes,path);
      const b=row(),c=column();
      const text=pair?pct(b)+"%A0".repeat(before)+pct(c)+suffix:pct(b)+suffix;
      assert.equal(ctx.count,b-lo+1,path);
      assert.equal(ctx.errorCount,0,path);
      assert.equal(pair?ctx.indexB:ctx.index,b,path);
      if (pair) {
        assert.equal(ctx.indexC,c,path);
        assert.equal(ctx.hexB,pct(b),path);
        assert.equal(ctx.hexC,pct(c),path);
      } else assert.equal(ctx.hex,pct(b),path);
      if (short) {
        assert.equal(ctx.len,c,path);
        assert.equal(ctx.str,"",path);
      }
      if (short || pair) assert.equal(ctx.result,true,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],text,path);
      reads++;
      assert.equal(generated,helperCount(),path);
      return errors(ctx,path,fn,self,args,seen);
    });
  }
  return result=>{
    assert.equal(result,undefined,path);
    assert.equal(ctx.errorCount,0,path);
    assert.equal(ctx.indexO,0,path);
    assert.equal(ctx.count,hi-lo+1,path);
    assert.equal(pair?ctx.indexB:ctx.index,hi+1,path);
    for (const key of ["hexP","hexO","indexP"]) {
      assert.ok(Object.hasOwn(ctx,key),path);
      assert.equal(ctx[key],undefined,path);
    }
    if (pair) {
      assert.equal(ctx.indexC,col+count,path);
      assert.equal(ctx.hexB,pct(hi),path);
      assert.equal(ctx.hexC,pct(col+count-1),path);
    } else assert.equal(ctx.hex,pct(hi),path);
    if (short) {
      assert.equal(ctx.len,count,path);
      assert.equal(ctx.str,"",path);
    }
    if (pair || short) assert.equal(ctx.result,true,path);
    if (instrument) {
      assert.equal(generated,helperCount(),path);
      assert.equal(reads,probes,path);
      assert.equal(seen.size,probes,path);
    }
  };
}

function monitor(ctx,row,mode,spec,source) {
  const guard = gate;
  guard.requireSource(row,spec,source);
  const finish = capture(ctx,row.path,spec,false);
  return result => {
    finish(result);
    guard.trace(row,mode,spec,source,other => capture(other,row.path,spec,true));
  };
}

export const uriReject = makeObserver(cases,monitor);
