import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/decodeURI/S15.1.3.1_A1.1_T1.js",{"sha256":"bf9652de96b4093bb5cda9bdb7dea67f204231355c2864caa1a2f4cbbc687bc5","kind":"caught","probes":4,"profile":"uriLiteral","name":"decodeURI","seq":[["%"],["%A"],["%1"],["% "]]}],
  ["test/built-ins/decodeURI/S15.1.3.1_A3_T1.js",{"sha256":"471b3dd40ea2be85fde35f6d377cd53ae91c7dd88bafbac1120b27be14f3d0f0","kind":"literal","probes":11,"profile":"uriLiteral","name":"decodeURI","seq":[["%3B","%3B"],["%2F","%2F"],["%3F","%3F"],["%3A","%3A"],["%40","%40"],["%26","%26"],["%3D","%3D"],["%2B","%2B"],["%24","%24"],["%2C","%2C"],["%23","%23"]]}],
  ["test/built-ins/decodeURI/S15.1.3.1_A3_T2.js",{"sha256":"0fbb898cb88480826c7e079bcb57bfd67f7e2e114e78e051bcdbabe43deb48f1","kind":"literal","probes":11,"profile":"uriLiteral","name":"decodeURI","seq":[["%3b","%3b"],["%2f","%2f"],["%3f","%3f"],["%3a","%3a"],["%40","%40"],["%26","%26"],["%3d","%3d"],["%2b","%2b"],["%24","%24"],["%2c","%2c"],["%23","%23"]]}],
  ["test/built-ins/decodeURI/S15.1.3.1_A3_T3.js",{"sha256":"79329c236c3e1966871ac4017b7ed65d1761aed526fc5365afa3a7d3a2e5ae66","kind":"literal","probes":2,"profile":"uriLiteral","name":"decodeURI","seq":[["%3B%2F%3F%3A%40%26%3D%2B%24%2C%23","%3B%2F%3F%3A%40%26%3D%2B%24%2C%23"],["%3b%2f%3f%3a%40%26%3d%2b%24%2c%23","%3b%2f%3f%3a%40%26%3d%2b%24%2c%23"]]}],
  ["test/built-ins/decodeURI/S15.1.3.1_A4_T1.js",{"sha256":"79d30ec094d4ec1e3664bc39307dd1f86951c8044c8722506bda260d0de4cfac","kind":"literal","probes":3,"profile":"uriLiteral","name":"decodeURI","seq":[["http://unipro.ru/0123456789","http://unipro.ru/0123456789"],["%41%42%43%44%45%46%47%48%49%4A%4B%4C%4D%4E%4F%50%51%52%53%54%55%56%57%58%59%5A","ABCDEFGHIJKLMNOPQRSTUVWXYZ"],["%61%62%63%64%65%66%67%68%69%6A%6B%6C%6D%6E%6F%70%71%72%73%74%75%76%77%78%79%7A","abcdefghijklmnopqrstuvwxyz"]]}],
  ["test/built-ins/decodeURI/S15.1.3.1_A4_T2.js",{"sha256":"d1a8b96b055dcce658be602a177431ffdd68821a32747e52c63dfddb23636ca4","kind":"literal","probes":3,"profile":"uriLiteral","name":"decodeURI","seq":[["http://ru.wikipedia.org/wiki/%d0%ae%D0%bd%D0%B8%D0%BA%D0%BE%D0%B4","http://ru.wikipedia.org/wiki/Юникод"],["http://ru.wikipedia.org/wiki/%D0%AE%D0%BD%D0%B8%D0%BA%D0%BE%D0%B4#%D0%A1%D1%81%D1%8B%D0%BB%D0%BA%D0%B8","http://ru.wikipedia.org/wiki/Юникод#Ссылки"],["http://ru.wikipedia.org/wiki/%D0%AE%D0%BD%D0%B8%D0%BA%D0%BE%D0%B4%23%D0%92%D0%B5%D1%80%D1%81%D0%B8%D0%B8%20%D0%AE%D0%BD%D0%B8%D0%BA%D0%BE%D0%B4%D0%B0","http://ru.wikipedia.org/wiki/Юникод%23Версии Юникода"]]}],
  ["test/built-ins/decodeURI/S15.1.3.1_A4_T3.js",{"sha256":"30fc1d65f6d0bc58c21bc2c6eb54d063ef505d2326f02385bf9d01e5c7a137dd","kind":"literal","probes":4,"profile":"uriLiteral","name":"decodeURI","seq":[["http://unipro.ru/%0Aabout","http://unipro.ru/\nabout"],["http://unipro.ru/%0Babout","http://unipro.ru/\u000babout"],["http://unipro.ru/%0Cabout","http://unipro.ru/\fabout"],["http://unipro.ru/%0Dabout","http://unipro.ru/\rabout"]]}],
  ["test/built-ins/decodeURI/S15.1.3.1_A4_T4.js",{"sha256":"df7af38752f00d1e2520c5e1cb6b1b54a82a58252e1c2f5f8ecf2b83ee4b6de9","kind":"literal","probes":4,"profile":"uriLiteral","name":"decodeURI","seq":[["",""],["http:%2f%2Funipro.ru","http:%2f%2Funipro.ru"],["http://www.google.ru/support/jobs/bin/static.py%3Fpage%3dwhy-ru.html%26sid%3Dliveandwork","http://www.google.ru/support/jobs/bin/static.py%3Fpage%3dwhy-ru.html%26sid%3Dliveandwork"],["http://en.wikipedia.org/wiki/UTF-8%23Description","http://en.wikipedia.org/wiki/UTF-8%23Description"]]}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A1.1_T1.js",{"sha256":"a9390ab59612ba7b9ad4a7293a55c86efc23828b4345ed0c7816305756e90aa6","kind":"caught","probes":4,"profile":"uriLiteral","name":"decodeURIComponent","seq":[["%"],["%A"],["%1"],["% "]]}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A3_T1.js",{"sha256":"656d30913ca52075a485747372a3950c78c90977ed46449c3f39e0dc4cd0bad9","kind":"literal","probes":11,"profile":"uriLiteral","name":"decodeURIComponent","seq":[["%3B",";"],["%2F","/"],["%3F","?"],["%3A",":"],["%40","@"],["%26","&"],["%3D","="],["%2B","+"],["%24","$"],["%2C",","],["%23","#"]]}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A3_T2.js",{"sha256":"e8eb28a15f1f7e8158d910612f8ba81a99f6d4c501ef52a1e872ef8bb4aefff7","kind":"literal","probes":11,"profile":"uriLiteral","name":"decodeURIComponent","seq":[["%3b",";"],["%2f","/"],["%3f","?"],["%3a",":"],["%40","@"],["%26","&"],["%3d","="],["%2b","+"],["%24","$"],["%2c",","],["%23","#"]]}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A3_T3.js",{"sha256":"59365b887a22b8d797f5d1d5dc7d0820466dd45ac7e31716d006fa9e0a1b4ee8","kind":"literal","probes":2,"profile":"uriLiteral","name":"decodeURIComponent","seq":[["%3B%2F%3F%3A%40%26%3D%2B%24%2C%23",";/?:@&=+$,#"],["%3b%2f%3f%3a%40%26%3d%2b%24%2c%23",";/?:@&=+$,#"]]}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A4_T1.js",{"sha256":"15bdc3b9f02ae70881899b97333a1007c665b50bd7506168c5bd4cc962e1b994","kind":"literal","probes":3,"profile":"uriLiteral","name":"decodeURIComponent","seq":[["http://unipro.ru/0123456789","http://unipro.ru/0123456789"],["%41%42%43%44%45%46%47%48%49%4A%4B%4C%4D%4E%4F%50%51%52%53%54%55%56%57%58%59%5A","ABCDEFGHIJKLMNOPQRSTUVWXYZ"],["%61%62%63%64%65%66%67%68%69%6A%6B%6C%6D%6E%6F%70%71%72%73%74%75%76%77%78%79%7A","abcdefghijklmnopqrstuvwxyz"]]}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A4_T2.js",{"sha256":"b568cc7c1e3f4fc1536e23fb1bce3104ff73a66bdc48c1a1e6fe96fc880650af","kind":"literal","probes":3,"profile":"uriLiteral","name":"decodeURIComponent","seq":[["http://ru.wikipedia.org/wiki/%d0%ae%D0%bd%D0%B8%D0%BA%D0%BE%D0%B4","http://ru.wikipedia.org/wiki/Юникод"],["http://ru.wikipedia.org/wiki/%D0%AE%D0%BD%D0%B8%D0%BA%D0%BE%D0%B4#%D0%A1%D1%81%D1%8B%D0%BB%D0%BA%D0%B8","http://ru.wikipedia.org/wiki/Юникод#Ссылки"],["http://ru.wikipedia.org/wiki/%D0%AE%D0%BD%D0%B8%D0%BA%D0%BE%D0%B4%23%D0%92%D0%B5%D1%80%D1%81%D0%B8%D0%B8%20%D0%AE%D0%BD%D0%B8%D0%BA%D0%BE%D0%B4%D0%B0","http://ru.wikipedia.org/wiki/Юникод#Версии Юникода"]]}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A4_T3.js",{"sha256":"13f25cc17f6795c95a2f51275cbd8f341149eb1d7810265207f53d998cfbca3f","kind":"literal","probes":4,"profile":"uriLiteral","name":"decodeURIComponent","seq":[["http://unipro.ru/%0Aabout","http://unipro.ru/\nabout"],["http://unipro.ru/%0Babout","http://unipro.ru/\u000babout"],["http://unipro.ru/%0Cabout","http://unipro.ru/\fabout"],["http://unipro.ru/%0Dabout","http://unipro.ru/\rabout"]]}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A4_T4.js",{"sha256":"568a219c5d08758d037df0f12136a901d49c7882c548808840a4f0946062303d","kind":"literal","probes":4,"profile":"uriLiteral","name":"decodeURIComponent","seq":[["",""],["http://unipro.ru","http://unipro.ru"],["http:%2f%2Fwww.google.ru/support/jobs/bin/static.py%3Fpage%3dwhy-ru.html%26sid%3Dliveandwork","http://www.google.ru/support/jobs/bin/static.py?page=why-ru.html&sid=liveandwork"],["http:%2F%2Fen.wikipedia.org/wiki/UTF-8%23Description","http://en.wikipedia.org/wiki/UTF-8#Description"]]}],
  ["test/built-ins/decodeURIComponent/throw-URIError.js",{"sha256":"f8fd88920ccbe9d45e319cdec2764e9bbd909847f9e3e0ca4eedaeef2a451e2f","kind":"asserted","probes":5,"profile":"uriLiteral","name":"decodeURIComponent","seq":[["%ED%BF%BF","CHECK1"],["%C0%AF","CHECK2"],["%ED%7F%BF","CHECK3"],["%ED%BF","CHECK4"],["%F4%90%80%80","CHECK5"]]}],
  ["test/built-ins/encodeURI/S15.1.3.3_A3.3_T1.js",{"sha256":"350fa3d4dec70272ba12fe7b58af5680050ea2032fb7218c80940f31e96fdf18","kind":"literal","probes":1,"profile":"uriLiteral","name":"encodeURI","seq":[["#","#"]]}],
  ["test/built-ins/encodeURI/S15.1.3.3_A4_T1.js",{"sha256":"ce749372e6b72c2fc776ce1dbd40147f5e5ad46288466d2898899a8146ba3dcc","kind":"literal","probes":3,"profile":"uriLiteral","name":"encodeURI","seq":[["http://unipro.ru/0123456789","http://unipro.ru/0123456789"],["aAbBcCdDeEfFgGhHiIjJkKlLmMnNoOpPqQrRsStTuUvVwWxXyYzZ","aAbBcCdDeEfFgGhHiIjJkKlLmMnNoOpPqQrRsStTuUvVwWxXyYzZ"],["aA_bB-cC.dD!eE~fF*gG'hH(iI)jJ;kK/lL?mM:nN@oO&pP=qQ+rR$sS,tT9uU8vV7wW6xX5yY4zZ","aA_bB-cC.dD!eE~fF*gG'hH(iI)jJ;kK/lL?mM:nN@oO&pP=qQ+rR$sS,tT9uU8vV7wW6xX5yY4zZ"]]}],
  ["test/built-ins/encodeURI/S15.1.3.3_A4_T2.js",{"sha256":"114f1a8104181e107c36e58b4c0a86a11a9401a2dc1ce8f3902380e850b7c457","kind":"literal","probes":3,"profile":"uriLiteral","name":"encodeURI","seq":[["http://ru.wikipedia.org/wiki/Юникод","http://ru.wikipedia.org/wiki/%D0%AE%D0%BD%D0%B8%D0%BA%D0%BE%D0%B4"],["http://ru.wikipedia.org/wiki/Юникод#Ссылки","http://ru.wikipedia.org/wiki/%D0%AE%D0%BD%D0%B8%D0%BA%D0%BE%D0%B4#%D0%A1%D1%81%D1%8B%D0%BB%D0%BA%D0%B8"],["http://ru.wikipedia.org/wiki/Юникод#Версии Юникода","http://ru.wikipedia.org/wiki/%D0%AE%D0%BD%D0%B8%D0%BA%D0%BE%D0%B4#%D0%92%D0%B5%D1%80%D1%81%D0%B8%D0%B8%20%D0%AE%D0%BD%D0%B8%D0%BA%D0%BE%D0%B4%D0%B0"]]}],
  ["test/built-ins/encodeURI/S15.1.3.3_A4_T3.js",{"sha256":"477f83261cfa98a811a1c4832bd1ed07f9126b05b20e2591d2f42ba4510855d7","kind":"literal","probes":4,"profile":"uriLiteral","name":"encodeURI","seq":[["http://unipro.ru/\nabout","http://unipro.ru/%0Aabout"],["http://unipro.ru/\u000babout","http://unipro.ru/%0Babout"],["http://unipro.ru/\fabout","http://unipro.ru/%0Cabout"],["http://unipro.ru/\rabout","http://unipro.ru/%0Dabout"]]}],
  ["test/built-ins/encodeURI/S15.1.3.3_A4_T4.js",{"sha256":"68c0b16711934d487754f8563495df36fc72d42383a487e9b7098704789264a8","kind":"literal","probes":4,"profile":"uriLiteral","name":"encodeURI","seq":[["",""],["http://unipro.ru","http://unipro.ru"],["http://www.google.ru/support/jobs/bin/static.py?page=why-ru.html&sid=liveandwork","http://www.google.ru/support/jobs/bin/static.py?page=why-ru.html&sid=liveandwork"],["http://en.wikipedia.org/wiki/UTF-8#Description","http://en.wikipedia.org/wiki/UTF-8#Description"]]}],
  ["test/built-ins/encodeURIComponent/S15.1.3.4_A3.3_T1.js",{"sha256":"36746c45752c245b794b42b70048224a625a2d758f88319a01f6e63fc7ec64a7","kind":"literal","probes":1,"profile":"uriLiteral","name":"encodeURIComponent","seq":[["#","%23"]]}],
  ["test/built-ins/encodeURIComponent/S15.1.3.4_A4_T1.js",{"sha256":"c2fca6a43e1abff6de65e0396df57494201a0a2f09065f56d0340b3e8669e1c6","kind":"literal","probes":3,"profile":"uriLiteral","name":"encodeURIComponent","seq":[["http://unipro.ru/0123456789","http%3A%2F%2Funipro.ru%2F0123456789"],["aAbBcCdDeEfFgGhHiIjJkKlLmMnNoOpPqQrRsStTuUvVwWxXyYzZ","aAbBcCdDeEfFgGhHiIjJkKlLmMnNoOpPqQrRsStTuUvVwWxXyYzZ"],[";/?:@&=+$,","%3B%2F%3F%3A%40%26%3D%2B%24%2C"]]}],
  ["test/built-ins/encodeURIComponent/S15.1.3.4_A4_T2.js",{"sha256":"233f029439eb6b414dbb1d3fdc2aba9e3ea1a56f86106cf003f95de792892b25","kind":"literal","probes":3,"profile":"uriLiteral","name":"encodeURIComponent","seq":[["http://ru.wikipedia.org/wiki/Юникод","http%3A%2F%2Fru.wikipedia.org%2Fwiki%2F%D0%AE%D0%BD%D0%B8%D0%BA%D0%BE%D0%B4"],["http://ru.wikipedia.org/wiki/Юникод#Ссылки","http%3A%2F%2Fru.wikipedia.org%2Fwiki%2F%D0%AE%D0%BD%D0%B8%D0%BA%D0%BE%D0%B4%23%D0%A1%D1%81%D1%8B%D0%BB%D0%BA%D0%B8"],["http://ru.wikipedia.org/wiki/Юникод#Версии Юникода","http%3A%2F%2Fru.wikipedia.org%2Fwiki%2F%D0%AE%D0%BD%D0%B8%D0%BA%D0%BE%D0%B4%23%D0%92%D0%B5%D1%80%D1%81%D0%B8%D0%B8%20%D0%AE%D0%BD%D0%B8%D0%BA%D0%BE%D0%B4%D0%B0"]]}],
  ["test/built-ins/encodeURIComponent/S15.1.3.4_A4_T3.js",{"sha256":"9878a51cb6700a72ed4d140ab4727463c0212ba725765732814e861db8052c24","kind":"literal","probes":4,"profile":"uriLiteral","name":"encodeURIComponent","seq":[["http://unipro.ru/\nabout","http%3A%2F%2Funipro.ru%2F%0Aabout"],["http://unipro.ru/\u000babout","http%3A%2F%2Funipro.ru%2F%0Babout"],["http://unipro.ru/\fabout","http%3A%2F%2Funipro.ru%2F%0Cabout"],["http://unipro.ru/\rabout","http%3A%2F%2Funipro.ru%2F%0Dabout"]]}],
  ["test/built-ins/encodeURIComponent/S15.1.3.4_A4_T4.js",{"sha256":"9722c76a71e88c3082a0ce9e4e077f1fa9bb08feb4ab225c22bc6bbbad175764","kind":"literal","probes":4,"profile":"uriLiteral","name":"encodeURIComponent","seq":[["",""],["http://unipro.ru","http%3A%2F%2Funipro.ru"],["http://www.google.ru/support/jobs/bin/static.py?page=why-ru.html&sid=liveandwork","http%3A%2F%2Fwww.google.ru%2Fsupport%2Fjobs%2Fbin%2Fstatic.py%3Fpage%3Dwhy-ru.html%26sid%3Dliveandwork"],["http://en.wikipedia.org/wiki/UTF-8#Description","http%3A%2F%2Fen.wikipedia.org%2Fwiki%2FUTF-8%23Description"]]}],
]);

const profile = "uriLiteral";
const helpers = new Map(scripts);
const gate = pinned(cases,new Map([[profile,{includes:[],modes:["sloppy","strict"],flags:[]}]]),helpers);
export const { verifyEval, permitsEval } = gate;

function track(holder,key,apply) {
  const d=Object.getOwnPropertyDescriptor(holder,key);
  assert.equal(typeof d?.value,"function");
  Object.defineProperty(holder,key,{...d,value:new Proxy(d.value,{apply})});
}

function capture(ctx,path,spec,instrument) {
  const {name,seq,kind}=spec;
  const native=ctx.URIError;
  const source=ctx[name];
  assert.equal(typeof source,"function",path);
  assert.equal(source.length,1,path);
  const errors=new WeakSet();
  let calls=0,observed=0;
  if(instrument) {
    track(ctx,name,(fn,self,args)=>{
      assert.equal(fn,source,path);
      assert.equal(args.length,1,path);
      assert.ok(calls<seq.length,path);
      const [input,expected]=seq[calls++];
      assert.equal(args[0],input,path);
      if(kind==="literal") {
        const result=Reflect.apply(fn,self,args);
        assert.equal(result,expected,path);
        return result;
      }
      assert.equal(calls,observed+1,path);
      let trouble;
      try { Reflect.apply(fn,self,args); }
      catch(e) { trouble=e; }
      assert.equal(Object.getPrototypeOf(trouble),native.prototype,path);
      assert.equal(trouble.constructor,native,path);
      assert.ok(!errors.has(trouble),path);
      errors.add(trouble);
      throw trouble;
    });
    if(kind==="caught") {
      ctx.URIError=new Proxy(native,{get(f,k,r) {
        const original=Reflect.get(f,k,r);
        if(k!==ctx.Symbol.hasInstance) return original;
        return function(e) {
          assert.equal(calls,observed+1,path);
          assert.ok(errors.has(e),path);
          const result=Reflect.apply(original,f,[e]);
          assert.equal(result,true,path);
          observed++;
          return result;
        };
      }});
    }
    if(kind==="asserted") {
      track(ctx.assert,"throws",(fn,self,args)=>{
        assert.equal(args.length,3,path);
        assert.equal(args[0],native,path);
        assert.equal(args[1].name,seq[observed][1],path);
        assert.equal(typeof args[2],"string",path);
        assert.equal(calls,observed,path);
        const result=Reflect.apply(fn,self,args);
        assert.equal(result,undefined,path);
        assert.equal(calls,++observed,path);
        return result;
      });
    }
  }
  return result=>{
    assert.equal(result,undefined,path);
    if(kind==="caught") assert.equal(ctx.result,true,path);
    if(!instrument) {
      assert.equal(ctx[name],source,path);
      return;
    }
    assert.equal(calls,spec.probes,path);
    assert.equal(observed,kind==="literal"?0:spec.probes,path);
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

export const uriLiteral = makeObserver(cases,monitor);
