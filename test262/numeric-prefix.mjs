import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/parseFloat/15.1.2.3-2-1.js",{"sha256":"26ec6b4daf221e52a16fb923be6d3f28316c5d5db1704872bf88b1d5a4de9731","kind":"empty","probes":1,"profile":"numericPrefix","name":"parseFloat","message":true}],
  ["test/built-ins/parseFloat/S15.1.2.3_A1_T1.js",{"sha256":"12580248b7ca7c486957ec04aa100f3d47c3c4c2654a3a3f16771d2ddb40d1af","kind":"boolean","probes":2,"profile":"numericPrefix","name":"parseFloat","message":true}],
  ["test/built-ins/parseFloat/S15.1.2.3_A1_T3.js",{"sha256":"f58d4fc9f681de9c3cb0797c43d46f63198d4aa724ddeb6042a38c35477eefd9","kind":"nullish","probes":2,"profile":"numericPrefix","name":"parseFloat","message":true}],
  ["test/built-ins/parseFloat/S15.1.2.3_A3_T1.js",{"sha256":"4691c4a19c364d0ed8de3090effddc5ba1e431bfc4be79d9bf9c9bf456f1eaa8","kind":"invalid","probes":4,"profile":"numericPrefix","name":"parseFloat","message":true}],
  ["test/built-ins/parseFloat/S15.1.2.3_A3_T2.js",{"sha256":"5cdf4dd125972c332fe466bb6f6e377aa9f6e6a1842fed43748b669e88264bdb","kind":"exponent","probes":6,"profile":"numericPrefix","name":"parseFloat","message":true}],
  ["test/built-ins/parseFloat/S15.1.2.3_A3_T3.js",{"sha256":"31e781e94aad850c4b609f2c5ad79ce4cb575cc62a989c3b30f8b2087104c9e0","kind":"point","probes":4,"profile":"numericPrefix","name":"parseFloat","message":true}],
  ["test/built-ins/parseFloat/tonumber-numeric-separator-literal-dd-dot-dd-ep-sign-minus-dd-nsl-dd.js",{"sha256":"5c1fb92d0bcbb3141accfa38578f5417a5d85f393f3afe32a6cce6f53c8bf0e0","kind":"stop","probes":1,"profile":"numericPrefix","name":"parseFloat","message":false,"arg":"1.0e-1_0","value":0.1}],
  ["test/built-ins/parseFloat/tonumber-numeric-separator-literal-dd-dot-dd-ep-sign-minus-dds-nsl-dd.js",{"sha256":"f15a33f5673e849bb9f9e0c39d1aa08dd7cbcc2f25dff03c8bd25cd682d27d38","kind":"stop","probes":1,"profile":"numericPrefix","name":"parseFloat","message":false,"arg":"1.0e-10_0","value":1e-10}],
  ["test/built-ins/parseFloat/tonumber-numeric-separator-literal-dd-dot-dd-ep-sign-plus-dd-nsl-dd.js",{"sha256":"3696de8359d6ce5589d398841ce9012792e4635f814f282ab5d1f86be024fb47","kind":"stop","probes":1,"profile":"numericPrefix","name":"parseFloat","message":false,"arg":"1.0e+1_0","value":10}],
  ["test/built-ins/parseFloat/tonumber-numeric-separator-literal-dd-dot-dd-ep-sign-plus-dds-nsl-dd.js",{"sha256":"ceac570a1e16ee42c5f77743cee23ace1e87779bf379db5b824794a11681ce09","kind":"stop","probes":1,"profile":"numericPrefix","name":"parseFloat","message":false,"arg":"1.0e+10_0","value":10000000000}],
  ["test/built-ins/parseFloat/tonumber-numeric-separator-literal-dd-nsl-dd-one-of.js",{"sha256":"13d7d2faaf3bc0b11e5c4c1faf60011024ce024ff392f44b99728e15147d1fa1","kind":"repeat","probes":10,"profile":"numericPrefix","name":"parseFloat","message":false,"start":"1","value":1}],
  ["test/built-ins/parseFloat/tonumber-numeric-separator-literal-dds-dot-dd-nsl-dd-ep-dd.js",{"sha256":"da87ff9dc93ba85a1a596e328be466f5b5d93277654a4762267d906931b6d22b","kind":"stop","probes":1,"profile":"numericPrefix","name":"parseFloat","message":false,"arg":"10.00_01e2","value":10}],
  ["test/built-ins/parseFloat/tonumber-numeric-separator-literal-dds-nsl-dd.js",{"sha256":"649671341b46aa2bf217dafcd2eedc0846cc76a1bfa86ad430ff48a1784356d0","kind":"repeat","probes":10,"profile":"numericPrefix","name":"parseFloat","message":false,"start":"123456789","value":123456789}],
  ["test/built-ins/parseFloat/tonumber-numeric-separator-literal-dot-dd-nsl-dd-ep.js",{"sha256":"95829f823f981f887f3e4fea18545229f985cd53f36933ea49eb4f3234491950","kind":"stop","probes":1,"profile":"numericPrefix","name":"parseFloat","message":false,"arg":".0_1e2","value":0}],
  ["test/built-ins/parseFloat/tonumber-numeric-separator-literal-dot-dd-nsl-dds-ep.js",{"sha256":"eeea0d1d8ca679047e48c4e96ba6b0a70d7306cd8c7609d5e85ccf019f604324","kind":"stop","probes":1,"profile":"numericPrefix","name":"parseFloat","message":false,"arg":".1_01e2","value":0.1}],
  ["test/built-ins/parseFloat/tonumber-numeric-separator-literal-dot-dds-nsl-dd-ep.js",{"sha256":"4d2638defcf3d5340d6261762922553465492b6f421bc6c96cab5761cb10bb40","kind":"stop","probes":1,"profile":"numericPrefix","name":"parseFloat","message":false,"arg":".10_1e2","value":0.1}],
  ["test/built-ins/parseFloat/tonumber-numeric-separator-literal-dot-dds-nsl-dds-ep.js",{"sha256":"ebce9e8512175759a3eb8b583b56409ac548610ddb0dd586cf9f915a450365bc","kind":"stop","probes":1,"profile":"numericPrefix","name":"parseFloat","message":false,"arg":".00_01e2","value":0}],
  ["test/built-ins/parseFloat/tonumber-numeric-separator-literal-nzd-nsl-dd-one-of.js",{"sha256":"5a0320d77f82016c6fcf5f8bf77213d19f3a323691108e02c01413018a2c70cb","kind":"increase","probes":10,"profile":"numericPrefix","name":"parseFloat","message":false}],
  ["test/built-ins/parseFloat/tonumber-numeric-separator-literal-nzd-nsl-dd.js",{"sha256":"5e6ea722710677b3e0a03ace7e91bfc171283c1055854716f292ce244b3c6074","kind":"stop","probes":1,"profile":"numericPrefix","name":"parseFloat","message":false,"arg":"1_1","value":1}],
  ["test/built-ins/parseFloat/tonumber-numeric-separator-literal-nzd-nsl-dds.js",{"sha256":"49f7e0cdf65edded85e193c5bd9c0f04e09b2689477e47a1fe2bbe7917a50459","kind":"stop","probes":1,"profile":"numericPrefix","name":"parseFloat","message":false,"arg":"1_0123456789","value":1}],
  ["test/built-ins/parseFloat/tonumber-numeric-separator-literal-sign-plus-dds-nsl-dd.js",{"sha256":"ab7d09e61cf5e3e43256125b02a20065e437e4f3b05068cb41264e2626a697b0","kind":"repeat","probes":10,"profile":"numericPrefix","name":"parseFloat","message":false,"start":"+123456789","value":123456789}],
  ["test/built-ins/parseInt/15.1.2.2-2-1.js",{"sha256":"1892c10c84972aed25bcf7ef40b9b0992a11c32073c0683b577c34dcd5e086d3","kind":"empty","probes":1,"profile":"numericPrefix","name":"parseInt","message":true}],
  ["test/built-ins/parseInt/S15.1.2.2_A1_T1.js",{"sha256":"ad0b033ccace714207b0c04397d0335a0c1f00399f090a31b8b659b265c32b59","kind":"boolean","probes":2,"profile":"numericPrefix","name":"parseInt","message":true}],
  ["test/built-ins/parseInt/S15.1.2.2_A1_T3.js",{"sha256":"34ebd86a594e9098489a84201f35aa41466e4baf1928234762c8da9f6de50fa4","kind":"nullish","probes":2,"profile":"numericPrefix","name":"parseInt","message":true}],
  ["test/built-ins/parseInt/S15.1.2.2_A2_T1.js",{"sha256":"fb0150d16a1618feee0328168294d364ecb4b26526684e042e72384eb65d72ff","kind":"space","probes":6,"profile":"numericPrefix","name":"parseInt","message":true,"unit":9}],
  ["test/built-ins/parseInt/S15.1.2.2_A2_T2.js",{"sha256":"3131682c8a11b729f6b8c0662f03611d11e621829c7c4d5276dc21fefa0dce0c","kind":"space","probes":6,"profile":"numericPrefix","name":"parseInt","message":true,"unit":32}],
  ["test/built-ins/parseInt/S15.1.2.2_A2_T3.js",{"sha256":"b41c35a56633c925cf0bd0d36d9faa84f5d41d7b12bdb2e34b8ca9075e490852","kind":"space","probes":3,"profile":"numericPrefix","name":"parseInt","message":true,"unit":160}],
  ["test/built-ins/parseInt/S15.1.2.2_A2_T4.js",{"sha256":"094294d7dcd4cfc4e4f7fa6aec6b686630c29f06fe415612b67fcbe5ff63d6ef","kind":"space","probes":3,"profile":"numericPrefix","name":"parseInt","message":true,"unit":12}],
  ["test/built-ins/parseInt/S15.1.2.2_A2_T5.js",{"sha256":"56611d1ce2bda93418824e0f7d07c7f92c9b8fb798321c820323c87bda2c2d2f","kind":"space","probes":3,"profile":"numericPrefix","name":"parseInt","message":true,"unit":11}],
  ["test/built-ins/parseInt/S15.1.2.2_A2_T6.js",{"sha256":"879d21ba7c07b5b6945bb05451051b7f2209467cebbdd254b55253e95baced4e","kind":"space","probes":3,"profile":"numericPrefix","name":"parseInt","message":true,"unit":13}],
  ["test/built-ins/parseInt/S15.1.2.2_A2_T7.js",{"sha256":"aac50462eb54dbfc2cc0712f909f00f0d35c148da0a4e3c083b251c52b6973ad","kind":"space","probes":3,"profile":"numericPrefix","name":"parseInt","message":true,"unit":10}],
  ["test/built-ins/parseInt/S15.1.2.2_A2_T8.js",{"sha256":"839980d2d819f5e17f378535259f68d8e4e9be75ac07b0c297346131cddc8213","kind":"space","probes":3,"profile":"numericPrefix","name":"parseInt","message":true,"unit":8232}],
  ["test/built-ins/parseInt/S15.1.2.2_A2_T9.js",{"sha256":"18b3620ecbf4a896a3534b184e62d2b7478a629e552602dac2f679f20fc59447","kind":"space","probes":3,"profile":"numericPrefix","name":"parseInt","message":true,"unit":8233}],
  ["test/built-ins/parseInt/S15.1.2.2_A3.1_T1.js",{"sha256":"6dd0b126324d4e4ad26c68f8f8cb5d8680d5b5d52e63f1ecea1b477189527736","kind":"booleanRadix","probes":2,"profile":"numericPrefix","name":"parseInt","message":true}],
  ["test/built-ins/parseInt/S15.1.2.2_A3.1_T2.js",{"sha256":"7b597fd20c251e9e0fd3f68f4ca6c8c03fd3b0f79d4b2efa314a894d8ff70397","kind":"stringRadix","probes":3,"profile":"numericPrefix","name":"parseInt","message":true}],
  ["test/built-ins/parseInt/S15.1.2.2_A3.1_T3.js",{"sha256":"471f797aace0b41b9cb3408cd257ef9df0e99fd506f2277919b9bd01412f986e","kind":"nullRadix","probes":2,"profile":"numericPrefix","name":"parseInt","message":true}],
  ["test/built-ins/parseInt/S15.1.2.2_A3.2_T1.js",{"sha256":"892e02b19920c6e15d6371a8f71c267e82f740ee76de498aa81962f6c24a743b","kind":"nonfinite","probes":5,"profile":"numericPrefix","name":"parseInt","message":true}],
  ["test/built-ins/parseInt/S15.1.2.2_A3.2_T2.js",{"sha256":"139fb351103d70a2ecc86806cd073d4845f6a947e8f2e33305931ee273d7631f","kind":"fractional","probes":5,"profile":"numericPrefix","name":"parseInt","message":true}],
  ["test/built-ins/parseInt/S15.1.2.2_A3.2_T3.js",{"sha256":"03a2bf4cb0be992cd7c58598f376a6de2d47312c3935fd210cded67d0ac0d4f6","kind":"overflow","probes":4,"profile":"numericPrefix","name":"parseInt","message":true}],
  ["test/built-ins/parseInt/S15.1.2.2_A4.1_T1.js",{"sha256":"24de3d91890f50c15f5ad882d060534727ff706c738ade38e1be4a404694f1d4","kind":"zero","probes":13,"profile":"numericPrefix","name":"parseInt","message":true}],
  ["test/built-ins/parseInt/S15.1.2.2_A4.1_T2.js",{"sha256":"2f569b93b5570dbd3cd7064ff84ac8fe04d23b2baf2a46fc1e7d42528e25a40e","kind":"decimal","probes":13,"profile":"numericPrefix","name":"parseInt","message":true}],
  ["test/built-ins/parseInt/S15.1.2.2_A4.2_T1.js",{"sha256":"f137231cd334afdb67c598f2aebb6e40cb09dd7f783b4dc1057d8ab6e314cf07","kind":"invalidRadix","probes":12,"profile":"numericPrefix","name":"parseInt","message":true,"radix":1}],
  ["test/built-ins/parseInt/S15.1.2.2_A4.2_T2.js",{"sha256":"950273d6a033534de8167c3b098c643a0278a7e04e8271fe387ca57607dd72b5","kind":"invalidRadix","probes":12,"profile":"numericPrefix","name":"parseInt","message":true,"radix":37}],
  ["test/built-ins/parseInt/S15.1.2.2_A5.1_T1.js",{"sha256":"745937f849d52ed034e55a39c794f614d0b4b4f8c6a30f4fe99e7962331b8686","kind":"leading","probes":1,"profile":"numericPrefix","name":"parseInt","message":true}],
  ["test/built-ins/parseInt/S15.1.2.2_A5.2_T1.js",{"sha256":"c6439581d33e0c455a9d3e02bc94afb66aba41625d6f60eaa71e494a5799a40e","kind":"hex","probes":18,"profile":"numericPrefix","name":"parseInt","message":true}],
  ["test/built-ins/parseInt/S15.1.2.2_A5.2_T2.js",{"sha256":"b29bc22e8e23204ece30ff0d026e3abc4129656d9eb819bca8294f497676f79a","kind":"upper","probes":18,"profile":"numericPrefix","name":"parseInt","message":true}],
  ["test/built-ins/parseInt/S15.1.2.2_A7.1_T2.js",{"sha256":"7bbbabde13262914f9d84b95120cd5dfe7aa77e22f8f298be605b201f18d8a7f","kind":"absent","probes":5,"profile":"numericPrefix","name":"parseInt","message":true}],
  ["test/built-ins/parseInt/S15.1.2.2_A7.2_T2.js",{"sha256":"375a3f22fa55a9366e7d64fc3120a9d3e73d1b62cc4449f38bf7fa4abe0f5b5a","kind":"repunits","probes":20,"profile":"numericPrefix","name":"parseInt","message":true}],
  ["test/built-ins/parseInt/S15.1.2.2_A7.2_T3.js",{"sha256":"86b2bb5fdf25712b1d337cb330aa725bf11670a2003a1ed148cc08b75e434e6d","kind":"hexPowers","probes":20,"profile":"numericPrefix","name":"parseInt","message":true}],
  ["test/built-ins/parseInt/S15.1.2.2_A7.3_T2.js",{"sha256":"a8e6b3fda7950f9280b5439d03d24be3dff10f058f987919b8b73f2e7a3a47fc","kind":"negativeUnits","probes":20,"profile":"numericPrefix","name":"parseInt","message":true}],
  ["test/built-ins/parseInt/S15.1.2.2_A7.3_T3.js",{"sha256":"7363ec4f62a649a34a0ee05bdaf0a9bfdcf665e4df49a572bbf7acd6061deb4f","kind":"negativePowers","probes":20,"profile":"numericPrefix","name":"parseInt","message":true}],
]);

const profile = "numericPrefix";
const helpers = new Map(scripts);
const gate = pinned(cases,new Map([[profile,{includes:[],modes:["sloppy","strict"],flags:[]}]]),helpers);
export const { verifyEval, permitsEval } = gate;

// Every assertion has a known value and an ordered list of argument
// vectors. Some assertions call the global on both sides.
function plan({kind,arg,value,start,unit,radix}) {
  const invalid=xs=>xs.map(x=>[NaN,[x]]);
  const ten=f=>Array.from({length:10},(_,i)=>f(i));
  const base=(x,answer,n)=>[answer,["11",x],["11",n]];
  switch(kind) {
    case "empty": return invalid([""]);
    case "boolean": return invalid([true,false]);
    case "nullish": return invalid([undefined,null]);
    case "invalid": return invalid(["str","s1","","+"]);
    case "exponent": return invalid(["e1","e-1","E+1","E0","-.e-1",".e1"]);
    case "point": return invalid([".x","+x","infinity","A"]);
    case "stop": return [[value,[arg]]];
    case "repeat": return ten(i=>[value,[start+"_"+i]]);
    case "increase": return ten(i=>[i||1,[(i||1)+"_"+i]]);
    case "space": {
      const sp=String.fromCharCode(unit);
      const positive=n=>[1,[sp.repeat(n)+"1"],["1"]];
      const negative=n=>[-1,[sp.repeat(n)+"-1"],["-1"]];
      const rows=[positive(1),negative(2)];
      if(unit===9 || unit===32) {
        const k=unit===9 ? 3 : 7;
        rows.push(positive(1),positive(k),negative(2*k+2));
      }
      return [...rows,[NaN,[sp]]];
    }
    case "booleanRadix": return [base(false,11,10),[NaN,["11",true]]];
    case "stringRadix": return [base("2",3,2),base("0",11,10),base("",11,10)];
    case "nullRadix": return [undefined,null].map(x=>base(x,11,10));
    case "nonfinite": return [NaN,0,-0,Infinity,-Infinity].map(x=>base(x,11,10));
    case "fractional": return [2.1,2.5,2.9,2.000000000001,2.999999999999].map(x=>base(x,3,2));
    case "overflow": return [base(4294967298,3,2),base(4294967296,11,10),
      [NaN,["11",-2147483650]],base(-4294967294,3,2)];
    case "zero":
    case "decimal": return [...Array(12).keys(),9999].map(n=>
      [n,kind==="zero" ? [String(n),0] : [String(n)],[String(n),10]]);
    case "invalidRadix": return Array.from({length:12},(_,i)=>[NaN,[String(i),radix]]);
    case "leading": return [[10,["010"]]];
    case "hex":
    case "upper": return [...Array(16).keys(),14,0xabcdef].map(n=>{
      const digits=n.toString(16).toUpperCase();
      const left=(kind==="hex" ? "0x" : "0X")+digits;
      return [n,kind==="hex" || n===0 ? [left,0] : [left],[digits,16]];
    });
    case "absent": return invalid(["$0x","$0X","$$$",""," "]);
    case "repunits":
    case "negativeUnits": return Array.from({length:20},(_,i)=>{
      const minus=kind==="negativeUnits";
      const n=2**(i+1)-1;
      return [minus ? -n : n,[(minus ? "-" : "")+"1".repeat(i+1),2]];
    });
    case "hexPowers": return Array.from({length:20},(_,i)=>{
      const prefix=[1,3,5].includes(i) ? "0X" : "0x";
      return [Number(16n**BigInt(i)),[prefix+"1"+"0".repeat(i),16]];
    });
    case "negativePowers": return Array.from({length:20},(_,i)=>
      [-Number(10n**BigInt(i)),["-1"+"0".repeat(i),10]]);
    default: assert.fail(kind);
  }
}

function capture(ctx,path,spec,instrument) {
  const rows=plan(spec);
  assert.equal(rows.length,spec.probes,path);
  let checks=0,calls=0;
  const watch=(holder,name,apply)=>{
    const d=Object.getOwnPropertyDescriptor(holder,name);
    Object.defineProperty(holder,name,{...d,value:new Proxy(d.value,{apply})});
  };
  if(instrument) watch(ctx,spec.name,(fn,self,args)=>{
    assert.ok(checks<rows.length,path);
    const [answer,...inputs]=rows[checks];
    assert.ok(calls<inputs.length,path);
    assert.deepEqual([...args],inputs[calls++],path);
    const result=Reflect.apply(fn,self,args);
    assert.equal(result,answer,path);
    return result;
  });
  watch(ctx.assert,"sameValue",(fn,self,args)=>{
    assert.equal(self,ctx.assert,path);
    assert.ok(checks<rows.length,path);
    const [answer,...inputs]=rows[checks++];
    if(instrument) assert.equal(calls,inputs.length,path);
    calls=0;
    assert.equal(args.length,spec.message ? 3 : 2,path);
    assert.equal(args[0],answer,path);
    assert.equal(args[1],answer,path);
    if(spec.message) assert.equal(typeof args[2],"string",path);
    return Reflect.apply(fn,self,args);
  });
  return result=>{
    assert.equal(result,undefined,path);
    assert.equal(checks,rows.length,path);
    assert.equal(calls,0,path);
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

export const numericPrefix = makeObserver(cases,monitor);
