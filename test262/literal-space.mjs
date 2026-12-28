import assert from "node:assert/strict";
import { makeObserver, noFailure, sameChecks } from "./try-flow.mjs";
import { expectData } from "./annex-eval-common.mjs";

const cases = new Map([
  ["test/language/white-space/after-regular-expression-literal-carriage-return.js",{"sha256":"5f16ff80ca15dd008e1ddecb5c896dbef5728e062ae4e1fb6ca486a98daa5d50","unit":13,"profile":"literalSpace"}],
  ["test/language/white-space/after-regular-expression-literal-em-quad.js",{"sha256":"afea361241c038d42677ab232a5b299a94840b11af19bee36d6a6e70b976f8dc","unit":8193,"profile":"literalSpace"}],
  ["test/language/white-space/after-regular-expression-literal-em-space.js",{"sha256":"bdf6c4c89a61632a74c1ff98caf095aa868099d493fa58683426d4b6b455a9c0","unit":8195,"profile":"literalSpace"}],
  ["test/language/white-space/after-regular-expression-literal-en-quad.js",{"sha256":"910559503a29b2e90ebdc47cccd299d0ce350b044b770f2cd643e3e6004d8539","unit":8192,"profile":"literalSpace"}],
  ["test/language/white-space/after-regular-expression-literal-en-space.js",{"sha256":"6a0127fdcfb5d77fcc3c0bbebe38254ad6208af10addffbbdfde93d30a7372de","unit":8194,"profile":"literalSpace"}],
  ["test/language/white-space/after-regular-expression-literal-figure-space.js",{"sha256":"518f484594294e379b0c93105e9b0e702e6192671f22c8f1d501e04d590e631e","unit":8199,"profile":"literalSpace"}],
  ["test/language/white-space/after-regular-expression-literal-form-feed.js",{"sha256":"e996de0942b7900b01c8503622167ac85af5a0404f4ddd169d1909c4c96c6592","unit":12,"profile":"literalSpace"}],
  ["test/language/white-space/after-regular-expression-literal-four-per-em-space.js",{"sha256":"b795c36df2767323267c6a72c9dfb0e482f96b7b9cf503225a7ef3b4f4b751a1","unit":8197,"profile":"literalSpace"}],
  ["test/language/white-space/after-regular-expression-literal-hair-space.js",{"sha256":"375f42ef5ab664739f9fd72aa6fadd6c40851d2534c74cb2a086e5055ef21fb2","unit":8202,"profile":"literalSpace"}],
  ["test/language/white-space/after-regular-expression-literal-ideographic-space.js",{"sha256":"8d41fd2494c961b1dd6ee42bc30c896fc616775b46dc316cd8db18ff0dd3ddc9","unit":12288,"profile":"literalSpace"}],
  ["test/language/white-space/after-regular-expression-literal-line-feed.js",{"sha256":"e035ffa7aa33583c116d667b5a49f2aa04159b38debb6cd2bec818784a27a4df","unit":10,"profile":"literalSpace"}],
  ["test/language/white-space/after-regular-expression-literal-line-separator.js",{"sha256":"26be509d2cd0f3fef6b6f9f0a57b63da1a673de9b663d02e386a6796ac57afd7","unit":8232,"profile":"literalSpace"}],
  ["test/language/white-space/after-regular-expression-literal-medium-mathematical-space.js",{"sha256":"3c2dc5e368ed0af695eb7ec95fa41fb8e64a0ef1c7ca32f959e1918e2c54198e","unit":8287,"profile":"literalSpace"}],
  ["test/language/white-space/after-regular-expression-literal-nbsp.js",{"sha256":"638ff27c2ed3dd7c51fcad5b7c5b52a1357ea742e3a9f6d449ac11357e0318bd","unit":160,"profile":"literalSpace"}],
  ["test/language/white-space/after-regular-expression-literal-nnbsp.js",{"sha256":"809bd142a5deaae566d09d32dc917b202c7be434e895c540076d19dea25eda0e","unit":8239,"profile":"literalSpace"}],
  ["test/language/white-space/after-regular-expression-literal-ogham-space.js",{"sha256":"fa3537b68cf9bd29d35ff81ae7d1a6f3df8f60cd3d70681472b5e1d90ae70b2f","unit":5760,"profile":"literalSpace"}],
  ["test/language/white-space/after-regular-expression-literal-paragraph-separator.js",{"sha256":"a34402657fc9b8c92077dbcbf5562fc0f78d30e256e91dc49e72988403a32bed","unit":8233,"profile":"literalSpace"}],
  ["test/language/white-space/after-regular-expression-literal-punctuation-space.js",{"sha256":"1f0ea86d80de9cd6d37783bd6412b267ca37b7d7047427a56990335599e9e151","unit":8200,"profile":"literalSpace"}],
  ["test/language/white-space/after-regular-expression-literal-six-per-em-space.js",{"sha256":"614f3fa6b0810fcd086af73b1cf1c4be359513982e7390afd6a3dd71d622c533","unit":8198,"profile":"literalSpace"}],
  ["test/language/white-space/after-regular-expression-literal-space.js",{"sha256":"64cbcc748ce003fd8fe9e2f4622419c577fc06b2f52bfcc947aa9d786a5b091d","unit":32,"profile":"literalSpace"}],
  ["test/language/white-space/after-regular-expression-literal-tab.js",{"sha256":"abf8f48e6c02cebba38ba11c0e39a4f30a6791579074cef4ff3f1951b16e0180","unit":9,"profile":"literalSpace"}],
  ["test/language/white-space/after-regular-expression-literal-thin-space.js",{"sha256":"8dab215476e84f81f1b8f65f27f86607085dca02d3e627fabc66c4bec5828b2a","unit":8201,"profile":"literalSpace"}],
  ["test/language/white-space/after-regular-expression-literal-three-per-em-space.js",{"sha256":"1e93d409cc6782fcac8bc436a871f500e1e7fa25b658f41dfeeaa5ea2e4bcd16","unit":8196,"profile":"literalSpace"}],
  ["test/language/white-space/after-regular-expression-literal-vertical-tab.js",{"sha256":"cd0d11e982fa96d34c005d4f134b72cd5085c87e67f4956a0c12b1fe697d080c","unit":11,"profile":"literalSpace"}],
  ["test/language/white-space/after-regular-expression-literal-zwnbsp.js",{"sha256":"90a622ccde4abcd5c2ab45dd5d23341bbaf98f9845ee5cf6a96b3ae67897a1b0","unit":65279,"profile":"literalSpace"}],
]);

function install(ctx,{path},mode,spec,source) {
  assert.ok(source.endsWith("/x/g"+String.fromCodePoint(spec.unit)+";\n"),path);
  const clean = noFailure(ctx,path);
  const calls = sameChecks(ctx,path,[]);
  const proto = ctx.RegExp.prototype;
  const global = Object.getOwnPropertyDescriptor(proto,"global").get;
  const test = proto.test;
  return result => {
    clean();
    calls();
    assert.equal(Object.getPrototypeOf(result),proto,path);
    expectData(path,result,"lastIndex",0,true,false,false);
    assert.equal(Reflect.apply(global,result,[]),true,path);
    assert.equal(Reflect.apply(test,result,[""]),false,path);
    assert.equal(Reflect.apply(test,result,["x"]),true,path);
    expectData(path,result,"lastIndex",1,true,false,false);
  };
}

export const literalSpace = makeObserver(cases,install);
