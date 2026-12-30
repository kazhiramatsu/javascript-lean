import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, select } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/Function/15.3.5-1gs.js",{"sha256":"9b3ee4cafad19b788c5f3698b9572ef709ae76c271306f6ca916c6dad4f4c747","kind":"inactive","probes":1,"profile":"callerPolicyStrict","dynamic":false,"name":"fn","returned":false}],
  ["test/built-ins/Function/15.3.5-2gs.js",{"sha256":"d21df07617c1a9c7418ce97b23375cfe45b8421c6cf5d5aa8ec8b8b9db0045f5","kind":"inactive","probes":1,"profile":"callerPolicyStrict","dynamic":false,"name":"_15_3_5_1_gs","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-2gs.js",{"sha256":"1cc38d6c9b98668df6e9f09294bb56a22ef13b6a7191ddd1ecc7e7ce5e7eddb1","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-4gs.js",{"sha256":"6a11a58510509dcfbeef32b561ff1fb92e09ec2abf420ec1e3c6479581e12b57","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-6gs.js",{"sha256":"5305cd0e81a61de8c89158a54ae58b3a700b3a1fb922aa70accc7d89158670ec","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-8gs.js",{"sha256":"aaa141ca6a0e9a3b51baecf062552afb6a671122f33ac6ef4ab81d054226a804","kind":"guard","probes":1,"profile":"callerPolicyDynamic","dynamic":true,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-10gs.js",{"sha256":"ad2b9df16d940fb0a32bba81a828b424539cd9ede045262261b6b5c522b9aff6","kind":"guard","probes":1,"profile":"callerPolicyDynamic","dynamic":true,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-12gs.js",{"sha256":"632ac7bd8f22855dcee5d592cff09c3f82eab43c23a2315f03609ca5f672fd22","kind":"eval","probes":0,"profile":"callerLegacyDynamic","dynamic":true,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-14gs.js",{"sha256":"b4f4a348c131786262f7478d148411c7f25e4c25a09b473b30f80395db6d723e","kind":"eval","probes":0,"profile":"callerLegacyDynamic","dynamic":true,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-16gs.js",{"sha256":"f30ff0d48da9af9e581eb26ec1709e1c5f7b7482787126467bdc365429541110","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-18gs.js",{"sha256":"8deacf6f105c9a7e9247155fc3608859894dd6c6c03f5768b31151431309ecec","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-20gs.js",{"sha256":"b97cce401c95cd333cca0ab02b43abdb77d5b18f1a4f7e8b13fa9d3587c05402","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-30gs.js",{"sha256":"1cc08f394159dc0a1b5447d30d1f34cced67abd01e512d6e29688622d2e39b64","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-31gs.js",{"sha256":"bcd5469e9f2197ecea47aefc2e9295f8712941de0d2bf553234757fc43b50a83","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-32gs.js",{"sha256":"e1a214f72abb120844c4ec425c1a6cd5da6b2b1ec3691c6d12a8dbdc1cae1f63","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-33gs.js",{"sha256":"7a59e1615717c65041b3deabdca3484de2136ad5dc5386c1f4ac51aa84687c00","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-34gs.js",{"sha256":"aeb5c07defa2cc2224e1330946e3c8bdda9013e7b653b61927ed7a51df61c572","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-35gs.js",{"sha256":"1083294e24cec9a56de99be464e84a42dceae5da6776ed92218d7d3e28f592fb","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-36gs.js",{"sha256":"5cf6a912a318d74ac97137e09b867853aebe8e2e7376e96ec6bd3a70381c08e3","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-37gs.js",{"sha256":"07bf8a09c4aad78c8db2041a420cf2e6de7d72286e6342f0105343cea983e816","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-38gs.js",{"sha256":"d465dc6a80abc640ad0da8307826909626b3ddf19645df243ada285e3686910c","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-39gs.js",{"sha256":"1f5f6e3cdc3e045823254ef4f60c571dc7a32bf4799fbc5af265e50e346372e1","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-40gs.js",{"sha256":"1d9c38f8475166cdc7190cd510103210456b164020432ce33f77479ca98379e0","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-41gs.js",{"sha256":"b15d7289824ab0f2b50f8e7fabba915a8f97043caf1ab35904a8445f57feec5f","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-42gs.js",{"sha256":"d67c7d9c33f10965d9d9e288dfc48fa1b3be68bb9da1ad892504040a13006f3f","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-43gs.js",{"sha256":"07f9833150c9a35b21e31c20ee9abfab89cc33d9c835c8e1bdec4247f3e8a590","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-44gs.js",{"sha256":"698b74ff3f1cb0309f29eaee3725191040b9a55c461c5ce2140affbc251edb35","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-45gs.js",{"sha256":"06c6c6755bc9c0441a5224e304cb763ff9c6bde501fa9e2260570a90f271334b","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-46gs.js",{"sha256":"910625d206803c1352cf48b7d49d9127ec0183c93115054b2277a21abcae2877","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-47gs.js",{"sha256":"6d15704a1bd498eaccbd0dd02d84beb900d65a716b4e4f71ae51a2c5fd3b6633","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-49gs.js",{"sha256":"e3f56be81fe5a8435bb1254cffd0cf702869adfce56476fcd67507dffc78c982","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-51gs.js",{"sha256":"36a6a3045a9d3b7aea714d9eb81b6fce55952437e11ea24cea29bbb3f3309c4c","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-53gs.js",{"sha256":"826005abc0f17da7a985138c8c698a286737fd9c77b0f91acbda2f85dc5222db","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-55gs.js",{"sha256":"5de1b8a42da84e062f8c3fca499a4cbd1614179d3220056902f9b86f9306332d","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-56gs.js",{"sha256":"15b282a2a584022afda42b20530e307589df7ac1f26cd68b83c4c67c7f94becd","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-57gs.js",{"sha256":"025aeff82b4f600a19435f50ad884f65f4ea0f8687ab073496410c5f6cceabf7","kind":"guard","probes":1,"profile":"callerPolicyDynamic","dynamic":true,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-58gs.js",{"sha256":"d534f3af61bc3865e80131191256e28678e073894f9698ebc9b21621a103796b","kind":"guard","probes":1,"profile":"callerPolicyDynamic","dynamic":true,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-59gs.js",{"sha256":"2696660b35a9cb2938791816e1c5cbc9fffef698b69a1305e5361d2ae70e9262","kind":"guard","probes":1,"profile":"callerPolicyDynamic","dynamic":true,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-60gs.js",{"sha256":"3e8c6107fad04160403f588edbf51a1cd10de8b926a62d6dc8c8882fcddd75b5","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-61gs.js",{"sha256":"6f2247234d53f9be09292956ee086bf5c483929df2235efd652174bb68c94993","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-62gs.js",{"sha256":"ce46dce9d79b1d6285d50c293a232f763e9c273a424783c05092b4d94b56a1ac","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-63gs.js",{"sha256":"b733dcf454e4e1272b515e3b4ec6cc288b925fdf2814581c0638a7aeee99f549","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-64gs.js",{"sha256":"8e346039015f07f3f29f0381392781ef03b7819d3593fdcd9bf90bfc956d100a","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-65gs.js",{"sha256":"b4d4997e007a6c34ecfab4f88e1c32e032fd97fd2aece7ef4f6695d7ea06ec99","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-66gs.js",{"sha256":"bd07bdf93aaf5e9cdb80ecf1d819ff7a085189a719ff95aa0baa920bb79ab364","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-67gs.js",{"sha256":"1d5e096d163b8b2eee33cd2c1f1f802f4a15f61d9b72189364d5333a32f94113","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-68gs.js",{"sha256":"d14d2a87a5b4a58528396f3f05eb5a8525d09a3ff4a5b0a2c3fcec100c574547","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-69gs.js",{"sha256":"27d922a0a3c07ce6bd7fbd89098bbc2f5126f42c7fdcca63434f73896b01b5a3","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-70gs.js",{"sha256":"f572001ced65f8134fc3cd4972698dd3f4b73d4dc14c0082c0021e66ff2fe6bf","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-71gs.js",{"sha256":"062f566639630b25e9f707a255388416ff81c90a49a36ce9664293862135270d","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-72gs.js",{"sha256":"0986cf1ba7d41e1fd8be6987837a69d26885cccef93c25bc6b37d24c69c8cb3d","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-73gs.js",{"sha256":"c36e8b22f4e4c16d1c7fc120f7a49dda5d660f87fa92b582b4d02b28cf3dc1d7","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-74gs.js",{"sha256":"9e5c6061e17e94a28f0ed93c49086117baafd7bab38747bd1bf7982342d4867d","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-75gs.js",{"sha256":"343f52254406172b2537921c280c0161d37c1720eba6d1e1f90cf560ea987eac","kind":"wrapper","probes":0,"profile":"callerLegacy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-76gs.js",{"sha256":"1fa88b8b73c2654090331f897221dc945c0475a23a50453f869eeda861c8eca7","kind":"wrapper","probes":0,"profile":"callerLegacyDynamic","dynamic":true,"name":"gNonStrict","returned":true}],
  ["test/built-ins/Function/15.3.5.4_2-77gs.js",{"sha256":"06cf9ab8b27c0db1953dde1c5cda0c1e1afdbf38facadccda4e2842e4d8dfae2","kind":"wrapper","probes":0,"profile":"callerLegacyDynamic","dynamic":true,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-78gs.js",{"sha256":"9ee2fc634d8cb800564d33bdeebb0e2fb0a2499df2d24bc950dcedff2a7d0ad5","kind":"wrapper","probes":0,"profile":"callerLegacyDynamic","dynamic":true,"name":"gNonStrict","returned":true}],
  ["test/built-ins/Function/15.3.5.4_2-79gs.js",{"sha256":"81d382f1473aadc6a3716d9c096855fb2d8ab731e63c7a350ac3bafa7f9fd5d4","kind":"wrapper","probes":0,"profile":"callerLegacy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-80gs.js",{"sha256":"58f549eb98f0fb2e1e3b10b07a72f2f1d638bc20926bf39847fca05479f01140","kind":"wrapper","probes":0,"profile":"callerLegacy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-81gs.js",{"sha256":"e2329aa7461e4ed2834bb4aad8846998b040ebdc58ad38386313020eef3468dd","kind":"wrapper","probes":0,"profile":"callerLegacy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-82gs.js",{"sha256":"664c493a2c51a2fc89bb0136971da4291356bc45c7f807011827e748884d52de","kind":"wrapper","probes":0,"profile":"callerLegacy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-83gs.js",{"sha256":"1473d0da02466095dd20cc92109d5ff82ea98765daa79854b4ec0935c41b905b","kind":"wrapper","probes":0,"profile":"callerLegacy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-84gs.js",{"sha256":"df3f15351570797761adb50218e2b142d7f5778c19e65952d8affc5237197f4d","kind":"wrapper","probes":0,"profile":"callerLegacy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-85gs.js",{"sha256":"25821254b7ddd0bedab132d2d96ed9c5111101070e16e419b1b8dd9c29f77466","kind":"wrapper","probes":0,"profile":"callerLegacy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-86gs.js",{"sha256":"450a408abad36c99b4b94793ba778ed51ffcfeac6aa0a29e57073aec4cadfa4f","kind":"wrapper","probes":0,"profile":"callerLegacy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-87gs.js",{"sha256":"019575dff25bd219154596d76d2d532c29b0d66324e41c4ae71b35d3821e0a73","kind":"wrapper","probes":0,"profile":"callerLegacy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-88gs.js",{"sha256":"eac21d4e1a0d9a3aff969a19c4f581bcdc369b1fc1df66fce72f73180d4e44cd","kind":"wrapper","probes":0,"profile":"callerLegacy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-89gs.js",{"sha256":"050beeddbe7330ea35e89e2043dfe7c47ad747135843434d7cbaab876d92bbc1","kind":"wrapper","probes":0,"profile":"callerLegacy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-90gs.js",{"sha256":"0e5c0ee9df6bdefd77c7d2a23a065ee1c60fd4f074f7d89cedc370dafc96799c","kind":"wrapper","probes":0,"profile":"callerLegacy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-91gs.js",{"sha256":"8cc5c2884bff29bddb849e61e1195234d9f1dcefeacca6d480f93232c78e73bf","kind":"wrapper","probes":0,"profile":"callerLegacy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-92gs.js",{"sha256":"9316d0bd80464c4517fff5b60a92532cb8a147069f82b3126b9640c2d34ff3cb","kind":"wrapper","probes":0,"profile":"callerLegacy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-93gs.js",{"sha256":"3afa7d90eb85b6459546248809ca8105e458a1891a8a2e32e21906edc0b8c986","kind":"wrapper","probes":0,"profile":"callerLegacy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-94gs.js",{"sha256":"b2af5f40687f4a3adfc7fe3c66e713ee4434d84b6b9e280f347d7dd5aa42e45a","kind":"guard","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-95gs.js",{"sha256":"e044dc989c9650a093a6a40ef693683bd4fd4401ee9cf1e3883d783d3c65a2c6","kind":"guard","probes":1,"profile":"callerPolicyDynamic","dynamic":true,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-96gs.js",{"sha256":"5b08ca8836a55868c39ff6176d0533ece051aef9f6598780f17bda6d4f181165","kind":"method","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrict","returned":false}],
  ["test/built-ins/Function/15.3.5.4_2-97gs.js",{"sha256":"f95e5bc6877b60dc7f5d38bd1a0b44138c5c14a14f22406a6a4ef053e0fe7c3d","kind":"bound","probes":1,"profile":"callerPolicy","dynamic":false,"name":"gNonStrictBindee","returned":false}],
]);

const sloppy = {flags:["noStrict"],modes:["sloppy"]};
const profiles = new Map([
  ["callerPolicyStrict",{flags:["onlyStrict"],modes:["strict"]}],
  ["callerPolicy",sloppy],
  ["callerPolicyDynamic",sloppy],
  ["callerLegacy",sloppy],
  ["callerLegacyDynamic",sloppy]
]);
export const { permitsEval, verifyEval, requireSource, trace } = pinned(cases,profiles);

function inherited(ctx,path) {
  const d = Object.getOwnPropertyDescriptor(ctx.Function.prototype,"caller");
  assert.equal(d.enumerable,false,path);
  assert.equal(d.configurable,true,path);
  assert.equal(typeof d.get,"function",path);
  assert.equal(typeof d.set,"function",path);
  assert.notEqual(d.get,d.set,path);
  return d;
}

function child(ctx,path,spec) {
  const inspected = spec.kind === "method"
    ? Object.getOwnPropertyDescriptor(ctx.o,"gNonStrict").get : ctx[spec.name];
  assert.equal(typeof inspected,"function",path);
  assert.equal(Object.getPrototypeOf(inspected),ctx.Function.prototype,path);
  assert.equal(Object.hasOwn(inspected,"caller"),false,path);
  if (spec.kind === "method") {
    assert.equal(Object.hasOwn(inspected,"prototype"),false,path);
  }
  if (spec.kind === "bound") {
    assert.equal(typeof ctx.gNonStrict,"function",path);
    assert.notEqual(ctx.gNonStrict,inspected,path);
    assert.equal(Object.hasOwn(ctx.gNonStrict,"prototype"),false,path);
  }
  return inspected;
}

function expectResult(ctx,path,spec,result) {
  if (spec.kind === "wrapper") {
    assert.equal(typeof ctx.f,"function",path);
    assert.equal(Object.hasOwn(ctx.f,"caller"),false,path);
    assert.notEqual(ctx.f,child(ctx,path,spec),path);
  }
  const expected = spec.kind === "eval" ? null : spec.returned ? ctx.f : undefined;
  assert.equal(result,expected,path);
}

// The callback runs once. The tested realm's own harness must catch a
// TypeError from the same realm. A failed assertion must escape.
function assertion(ctx,path,spec) {
  const Type = ctx.TypeError;
  let seen = 0;
  let error;
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,receiver,args) {
      assert.equal(++seen,spec.probes,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],Type,path);
      assert.equal(typeof args[1],"function",path);
      let n = 0;
      const inspected = new Proxy(args[1],{
        apply(thunk,base,argv) {
          assert.equal(++n,1,path);
          assert.equal(argv.length,0,path);
          try { Reflect.apply(thunk,base,argv); }
          catch (e) {
            assert.equal(Object.getPrototypeOf(e),Type.prototype,path);
            assert.equal(e.constructor,Type,path);
            error = e;
            throw e;
          }
          assert.fail(path);
        }
      });
      const result = Reflect.apply(fn,receiver,[Type,inspected]);
      assert.equal(result,undefined,path);
      assert.equal(n,1,path);
      assert.ok(error,path);
      return result;
    }
  });
  return () => {
    assert.equal(seen,spec.probes,path);
    assert.equal(error !== undefined,spec.probes === 1,path);
    return error;
  };
}

// Separate realm. Forward to the actual inherited getter with its original
// receiver, so a disclosure is checked by identity with that realm's f.
function inspect(ctx,path,spec) {
  const d = inherited(ctx,path);
  const proto = ctx.Function.prototype;
  const finish = assertion(ctx,path,spec);
  const log = [];
  const get = new Proxy(d.get,{
    apply(fn,receiver,args) {
      assert.equal(receiver,child(ctx,path,spec),path);
      assert.equal(args.length,0,path);
      try {
        const result = Reflect.apply(fn,receiver,args);
        log.push({result});
        return result;
      } catch (e) {
        log.push({error:e});
        throw e;
      }
    }
  });
  Object.defineProperty(proto,"caller",{...d,get});
  return result => {
    assert.equal(Object.getOwnPropertyDescriptor(proto,"caller").get,get,path);
    Object.defineProperty(proto,"caller",d);
    const caught = finish();
    expectResult(ctx,path,spec,result);
    switch (spec.kind) {
      case "inactive":
      case "method":
        assert.equal(log.length,1,path);
        assert.equal(log[0].error,caught,path);
        assert.ok(caught,path);
        break;
      case "guard":
      case "bound":
        assert.equal(log.length,2,path);
        assert.equal(log[0].result,null,path);
        assert.equal(log[1].result,null,path);
        assert.ok(caught,path);
        break;
      case "wrapper":
      case "eval":
        assert.equal(log.length,1,path);
        assert.equal(log[0].result,spec.kind === "wrapper" ? ctx.f : null,path);
        assert.equal(caught,undefined,path);
        break;
      default: assert.fail(path);
    }
  };
}

function monitor(ctx,row,mode,spec,source) {
  const {path} = row;
  requireSource(row,spec,source);
  const d = inherited(ctx,path);
  const finish = assertion(ctx,path,spec);
  return result => {
    finish();
    expectResult(ctx,path,spec,result);
    child(ctx,path,spec);
    const after = inherited(ctx,path);
    assert.equal(after.get,d.get,path);
    assert.equal(after.set,d.set,path);
    trace(row,mode,spec,source,aux => inspect(aux,path,spec));
  };
}

export const callerPolicyStrict = makeObserver(select(cases,"callerPolicyStrict"),monitor);
export const callerPolicy = makeObserver(select(cases,"callerPolicy"),monitor);
export const callerPolicyDynamic = makeObserver(select(cases,"callerPolicyDynamic"),monitor);
export const callerLegacy = makeObserver(select(cases,"callerLegacy"),monitor);
export const callerLegacyDynamic = makeObserver(select(cases,"callerLegacyDynamic"),monitor);
