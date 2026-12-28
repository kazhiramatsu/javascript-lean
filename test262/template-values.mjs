import assert from "node:assert/strict";
import { bindings, makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/expressions/tagged-template/invalid-escape-sequences.js",{"sha256":"28d6fe7e9ef74bddc9a2c5017ecb45803c29fa623acda93f48e028a746ef9ee2","kind":"invalid","probes":31,"profile":"templateValues","dynamic":false}],
  ["test/language/expressions/template-literal/mongolian-vowel-separator-eval.js",{"sha256":"ed35e7644c1602969c122532fdfbef1a0415f4667e0b9d7be2c7f67dfa9e657b","kind":"direct","probes":1,"profile":"templateValues","dynamic":true}],
  ["test/language/expressions/template-literal/mongolian-vowel-separator.js",{"sha256":"ef69f42b1865600cb6dc25ec0bc618cc70838c2448d478bf00e3b6f912133c49","kind":"mvs","probes":1,"profile":"templateValues","dynamic":false}],
  ["test/language/expressions/template-literal/no-sub.js",{"sha256":"3d90924d37fca644f7047960ac53f109ba73f3a706359d4ba436e79484a2dae2","kind":"simple","probes":1,"profile":"templateValues","dynamic":false}],
  ["test/language/expressions/template-literal/tv-character-escape-sequence.js",{"sha256":"1e7c2548911624f3ad2f50a3f39c7fa74721c6c7eb75a1f6c346dab6b71cb362","kind":"escapes","probes":30,"profile":"templateValues","dynamic":false}],
  ["test/language/expressions/template-literal/tv-hex-escape-sequence.js",{"sha256":"489b27b37b97ef9affceaecc1378cf49ae8edfa5d365f8f6e30a2414a5b50b5a","kind":"hex","probes":3,"profile":"templateValues","dynamic":false}],
  ["test/language/expressions/template-literal/tv-line-continuation.js",{"sha256":"9964cebb68a977b109f8ffe9d59a28084168f57dcdf1c16c7af2e9f558b1bc64","kind":"continuation","probes":9,"profile":"templateValues","dynamic":false}],
  ["test/language/expressions/template-literal/tv-line-terminator-sequence.js",{"sha256":"227b597ee498d45eb615e586d2d5c526d2a96e591cee19f34588d54f06eb42aa","kind":"line","probes":9,"profile":"templateValues","dynamic":false}],
  ["test/language/expressions/template-literal/tv-no-substitution.js",{"sha256":"2a16612a644bcf0b6915035046f091aa276fbb401731ffb0f27971abb0059263","kind":"empty","probes":6,"profile":"templateValues","dynamic":false}],
  ["test/language/expressions/template-literal/tv-null-character-escape-sequence.js",{"sha256":"dc89372117abe49a93b49d658a3a30fc62aaa3a3dc9f4aca0104502cf0bd7d61","kind":"null","probes":3,"profile":"templateValues","dynamic":false}],
  ["test/language/expressions/template-literal/tv-template-character.js",{"sha256":"65d9b5d42f0f6202b87d26f5f4edb9cdb85b1a35a6802004c536d4aa26d05804","kind":"character","probes":6,"profile":"templateValues","dynamic":false}],
  ["test/language/expressions/template-literal/tv-template-characters.js",{"sha256":"3338a193c64a6edb1484665ef5b2193f3b304993e3117890bcebc1cc6e5b29d6","kind":"raw","probes":3,"profile":"templateValues","dynamic":false}],
  ["test/language/expressions/template-literal/tv-template-head.js",{"sha256":"bb1d34f8549430c0399570e8896638ebc3c11aa6f4e16df3eece57b7fab5a7cd","kind":"head","probes":6,"profile":"templateValues","dynamic":false}],
  ["test/language/expressions/template-literal/tv-template-middle.js",{"sha256":"94f4df3d50331f06bf425bb3cd6464f9e42f3d71c310ab25333c95f6c42b8bc6","kind":"middle","probes":6,"profile":"templateValues","dynamic":false}],
  ["test/language/expressions/template-literal/tv-template-tail.js",{"sha256":"e22843500d3ba015744b270bb3c56b97be61040b276a1ee8cb505296ae948e37","kind":"tail","probes":6,"profile":"templateValues","dynamic":false}],
  ["test/language/expressions/template-literal/tv-utf16-escape-sequence.js",{"sha256":"5d6c901fa74af516e50a8a96b121f009f027545b7f92604740a1f313e6bcb8e2","kind":"utf16","probes":9,"profile":"templateValues","dynamic":false}],
  ["test/language/expressions/template-literal/tv-zwnbsp.js",{"sha256":"8c7fd6964a4be2c069e4873c6d1ff340874117a4c5dd2d55f61d11cc09ce011f","kind":"bom","probes":6,"profile":"templateValues","dynamic":false}],
]);


const profiles = new Map([["templateValues",{flags:[],modes:["sloppy","strict"]}]]);
const {verifyEval,permitsEval,requireSource} = pinned(cases,profiles);
export {verifyEval,permitsEval};

const invalid = "Cooked template value should be undefined for illegal escape sequences";
function pairs(kind) {
  const checks = [], eq = (x,...extra) => checks.push([x,x,...extra]);
  const block = (c,r,v,w) => { eq(c,v); eq(r,w); eq(1); };
  switch (kind) {
    case "invalid": {
      for (const raw of ["\\01","\\1","\\8","\\9","\\xg","\\xAg","\\u0","\\u0g",
        "\\u00g","\\u000g","\\u{g","\\u{0","\\u{10FFFFF}"]) {
        eq(undefined,invalid);
        eq(raw);
      }
      eq("inner");
      eq(undefined,invalid);
      eq("\\u{10FFFFF}");
      eq("right");
      eq("right");
      break;
    }
    case "direct": case "mvs": eq("\u180e"); break;
    case "simple": eq("NoSubstitutionTemplate"); break;
    case "escapes": {
      block("'","\\'","TV of NonEscapeCharacter","TRV of NonEscapeCharacter");
      const cases = [['"','"',"double quote"],["\\","\\","backslash"],["\b","b","backspace"],
        ["\f","f","form feed"],["\n","n","new line"],["\r","r","carriage return"],
        ["\t","t","tab"],["\v","v","line tabulation"],["\x60","\x60","backtick"]];
      for (const [c,d,label] of cases) {
        const suffix = " of SingleEscapeCharacter (" + label + ")";
        block(c,"\\"+d,"TV"+suffix,"TRV"+suffix);
      }
      break;
    }
    case "hex": block("A","\\x41","TV","TRV"); break;
    case "continuation": case "line": {
      for (const [text,label] of [["\n\n\n","Line Feed and Carriage Return"],
        ["\u2028","Line Separator"],["\u2029","Paragraph Separator"]]) {
        if (kind === "continuation") {
          block("",[...text].map(x=>"\\"+x).join(""),
            text === "\u2029" ? "Paragraph Separater" : label,label);
        } else block(text,text,label,label);
      }
      break;
    }
    case "empty": case "head": case "middle": case "tail":
      block("","","Template value (empty)","Template raw value (empty)");
      block("foo","foo","Template value (with content)","Template raw value (with content)");
      break;
    case "null": eq("\x00"); eq("\\0"); eq(1); break;
    case "character":
      for (const c of ["a","$"]) {
        const prefix = "\x60" + c + "\x60 character ";
        block(c,c,prefix+"TV",prefix+"TRV");
      }
      break;
    case "raw": eq("test"); eq(1); eq("test"); break;
    case "utf16":
      block("b","\\u0062","u Hex4Digits template value","u Hex4Digits template raw value");
      block("b","\\u{62}","u{ HexDigits } template value","u{ Hex4Digits } template raw value");
      block("b","\\u{000062}","u{ HexDigits } template value (with leading zeros)",
        "u{ HexDigits } template raw value (with leading zeros)");
      break;
    case "bom":
      for (const literal of [false,true]) {
        const label = literal ? "TV (specified via literal character)" :
          "TV (specified via unicode escape sequence)";
        block("\ufefftest",literal ? "\ufefftest" : "\\uFEFFtest",label,label);
      }
      break;
    default: assert.fail(kind);
  }
  return checks;
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const label = row.path + " [" + mode + "]";
  const evaluation = ctx.eval, clean = noFailure(ctx,label);
  const expected = pairs(spec.kind);
  assert.equal(expected.length,spec.probes,label);
  const finish = sameChecks(ctx,label,expected);
  const counter = ["direct","mvs","simple","invalid"].includes(spec.kind) ? null :
    spec.kind === "bom" ? "callCount" : "calls";
  const names = ["calls","callCount","s","cs","val","strs"];
  for (const x of names) assert.equal(x in ctx,false,label);
  if (counter) {
    ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{apply(fn,receiver,args) {
      assert.equal(receiver,ctx.assert,label);
      assert.equal(ctx[counter],1,label);
      return Reflect.apply(fn,receiver,args);
    }});
  }
  return result => {
    assert.equal(result,undefined,label);
    assert.equal(ctx.eval,evaluation,label);
    clean();
    finish();
    bindings(ctx,label,names,new Map(counter ? [[counter,1]] : []));
  };
}
export const templateValues = makeObserver(cases,monitor);
