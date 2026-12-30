import assert from "node:assert/strict";
import { makeObserver, noFailure, bindings, sameChecks } from "./try-flow.mjs";
import { select } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/future-reserved-words/_implements.js",{"sha256":"02b29743c12710d6fe5f6a1cf5a58d349af0031657bb0a025f60e44e29be657b","kind":"asserted","probes":1,"profile":"languageWords","name":"_implements","n":1}],
  ["test/language/future-reserved-words/abstract.js",{"sha256":"bccdf96f33e311c68404cd812f99d8cf1ededb6a014b23e338de4cbacf37ac5e","kind":"single","probes":0,"profile":"languageWords","name":"abstract","n":1}],
  ["test/language/future-reserved-words/boolean.js",{"sha256":"776cecc1cb18575258a23d74248a68966b0684888fb10067814fe70243b7f1b4","kind":"single","probes":0,"profile":"languageWords","name":"boolean","n":1}],
  ["test/language/future-reserved-words/byte.js",{"sha256":"679bf7e2e38d3592c4d867a1fa83f043f5b8e76aef2da642ea6459f730fd524f","kind":"single","probes":0,"profile":"languageWords","name":"byte","n":1}],
  ["test/language/future-reserved-words/char.js",{"sha256":"21e39fcc5d5cf87aaad18a4566e7517c49c0adfae7441476ff3a5f27740cda05","kind":"single","probes":0,"profile":"languageWords","name":"char","n":1}],
  ["test/language/future-reserved-words/double.js",{"sha256":"fefe8170ceed0949a9a650042a05d128c615d56777e493d171b7af72f9c687cb","kind":"single","probes":0,"profile":"languageWords","name":"double","n":1}],
  ["test/language/future-reserved-words/final.js",{"sha256":"a661db8bfb5ac2e23e5ae50dfdcfa972fb9a4d2130e871f25ce398577a1e25a8","kind":"single","probes":0,"profile":"languageWords","name":"final","n":1}],
  ["test/language/future-reserved-words/float.js",{"sha256":"5856ed0de331f1d09590ad7981bb1ffbf54a9a48adf621a7f2c7af46b9d0ee2e","kind":"single","probes":0,"profile":"languageWords","name":"float","n":1}],
  ["test/language/future-reserved-words/goto.js",{"sha256":"f02ddb343c5b978e77f749e94bce8630d2913f5dc884645705d5843fe4c425b6","kind":"single","probes":0,"profile":"languageWords","name":"goto","n":1}],
  ["test/language/future-reserved-words/implement.js",{"sha256":"4e6ec171d425c9e59d43737d16d8f5a491c56216e9203e9b8887d3c4c7dedf08","kind":"asserted","probes":1,"profile":"languageWords","name":"implement","n":1}],
  ["test/language/future-reserved-words/implements-titlecase.js",{"sha256":"84dff93407ea79a16a6e59c459b4776b24c90f6c18af0468279fcb542075c2f7","kind":"asserted","probes":1,"profile":"languageWords","name":"Implements","n":1}],
  ["test/language/future-reserved-words/implements-uppercase.js",{"sha256":"ac9a7fc1c1eaeb3430d8ea781eb6e5e66df963093e8f7b8c4e9804f8449aec1b","kind":"asserted","probes":1,"profile":"languageWords","name":"IMPLEMENTS","n":1}],
  ["test/language/future-reserved-words/implements.js",{"sha256":"e12b2e25187668946a878e5ac84fd111aa88f0ac1c13b1409ef065c79905800c","kind":"shadow","probes":0,"profile":"languageWordsSloppy","name":"implements","n":2}],
  ["test/language/future-reserved-words/implements0.js",{"sha256":"f4809ba55e47b3b83d54d72f6e3b0b032253f9c4372828b865945b28c8279ffb","kind":"asserted","probes":1,"profile":"languageWords","name":"implements0","n":1}],
  ["test/language/future-reserved-words/implementss.js",{"sha256":"2e6714ea2cfbeb687ccaf68d7dd8d202ad2ec68a1053396f383988e60df89766","kind":"asserted","probes":1,"profile":"languageWords","name":"implementss","n":1}],
  ["test/language/future-reserved-words/int.js",{"sha256":"ccb707b316691df00e3b50a0406b00809bde9539835e79ab9d7ab88b1b49a8e4","kind":"single","probes":0,"profile":"languageWords","name":"int","n":1}],
  ["test/language/future-reserved-words/interface.js",{"sha256":"bdd767bad850e3c3d0adf02ce1ac6ad61c63138c9d73b4bfb46cc0b9bebed71c","kind":"shadow","probes":0,"profile":"languageWordsSloppy","name":"interface","n":2}],
  ["test/language/future-reserved-words/long.js",{"sha256":"d53450ec5e785bcd0ae596d29261ac9e3a8afd99508f5ea75f29d0cb84ce8169","kind":"single","probes":0,"profile":"languageWords","name":"long","n":1}],
  ["test/language/future-reserved-words/native.js",{"sha256":"b35430af355b707f3d4aa58bd1b9f88e070363e8e2a8800b53f0d4de0adc474c","kind":"single","probes":0,"profile":"languageWords","name":"native","n":1}],
  ["test/language/future-reserved-words/package.js",{"sha256":"70e086d1148bb582d670b64a5442ab26a994452d52641628854b6401924823ff","kind":"shadow","probes":0,"profile":"languageWordsSloppy","name":"package","n":2}],
  ["test/language/future-reserved-words/private.js",{"sha256":"9b398ab4625d630defaac765588fb5dbb7fcdf554b10886b3e0c1adf08086829","kind":"shadow","probes":0,"profile":"languageWordsSloppy","name":"private","n":2}],
  ["test/language/future-reserved-words/protected.js",{"sha256":"5345d50a0bdd55c61173b7eb2f0a6e80b84445518e25c1aa7d809ddd7789dbec","kind":"shadow","probes":0,"profile":"languageWordsSloppy","name":"protected","n":2}],
  ["test/language/future-reserved-words/public.js",{"sha256":"e13cdeed174a3889c5d61f4efa0af6d8b37849106e08b0fbc1dd35026221be8d","kind":"shadow","probes":0,"profile":"languageWordsSloppy","name":"public","n":2}],
  ["test/language/future-reserved-words/short.js",{"sha256":"d1954ffcc9d46e372aed8253df22be7cc5e079158c93f9a35e75843dd5a5b5f9","kind":"single","probes":0,"profile":"languageWords","name":"short","n":1}],
  ["test/language/future-reserved-words/static.js",{"sha256":"55f83ebb4e7e9f77faf7cf520b76253bff8fcf746ddf4e15a2863b6f94e5da1e","kind":"shadow","probes":0,"profile":"languageWordsSloppy","name":"static","n":2}],
  ["test/language/future-reserved-words/synchronized.js",{"sha256":"ad10d6ce43db5a2420dcbfe12139d5700151c5c4f71f1111cec7da0f6be46ff0","kind":"single","probes":0,"profile":"languageWords","name":"synchronized","n":1}],
  ["test/language/future-reserved-words/throws.js",{"sha256":"949ec036d5426e5e2f7e31ae7584eb5ac133b1d160a310fdd32cc579857391e3","kind":"single","probes":0,"profile":"languageWords","name":"throws","n":1}],
  ["test/language/future-reserved-words/transient.js",{"sha256":"1d4b2961e0ea439f12716f9873c70f3801273f9c4d3219a61954d1a50a9ba8e5","kind":"single","probes":0,"profile":"languageWords","name":"transient","n":1}],
  ["test/language/future-reserved-words/volatile.js",{"sha256":"beeff1250c2f7de7aee5ccde7b867fa3bfda9706e973a344ee077e3d6cf763ec","kind":"single","probes":0,"profile":"languageWords","name":"volatile","n":1}],
  ["test/language/reserved-words/await-script.js",{"sha256":"db28c5449114ecbde80c342447ada982a9b421bad0f96eec41a6789af38a9003","kind":"bare","probes":0,"profile":"languageWords","name":"await","n":null}],
]);

function monitor(ctx,row,mode,spec) {
  const { name,kind,n } = spec;
  const { path } = row;
  assert.equal(name in ctx,false,path);
  if (kind === "shadow") assert.equal(mode,"sloppy",path);
  const before = new Set(Reflect.ownKeys(ctx));
  const noError = noFailure(ctx,path);
  const checks = kind === "asserted" ? [[n,n,name]] : [];
  const same = sameChecks(ctx,path,checks);
  assert.equal(checks.length,spec.probes,path);
  return result => {
    assert.equal(result,mode === "strict" && !checks.length ? "use strict" : undefined,path);
    noError();
    same();
    const added = Reflect.ownKeys(ctx).filter(key => !before.has(key));
    assert.deepEqual(added,[name],path);
    bindings(ctx,path,[name],new Map([[name,n === null ? undefined : n]]));
    const d = Object.getOwnPropertyDescriptor(ctx,name);
    assert.equal(Object.hasOwn(d,"value"),true,path);
  };
}
export const languageWords = makeObserver(select(cases,"languageWords"),monitor);
export const languageWordsSloppy = makeObserver(select(cases,"languageWordsSloppy"),monitor);
