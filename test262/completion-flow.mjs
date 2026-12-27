import assert from "node:assert/strict";
import { createHash } from "node:crypto";

const hashes = new Map([
  ["test/language/statements/do-while/cptn-abrupt-empty.js","bd8f5f2fa06db42a4c526c9131c4b25447d1811887e827051501d1511012017e"],
  ["test/language/statements/do-while/cptn-normal.js","a74c95e5a73361a3477be572cf62b289f2a510aecc32c522d424677b58a5e5ba"],
  ["test/language/statements/for-in/cptn-decl-abrupt-empty.js","6ca89e72d36f46574399662e52830505c0a66642c01dcb7967d1fa52a2e61a7f"],
  ["test/language/statements/for-in/cptn-decl-itr.js","0cb658d01c5b47d5b4fba3e7e01ff6d6930d91589dbb325b47c193c9207eea6b"],
  ["test/language/statements/for-in/cptn-decl-skip-itr.js","4edf040bcacb2fb225229e7e2fd6d1fea096a317a4adac425361b77ee3a55a96"],
  ["test/language/statements/for-in/cptn-decl-zero-itr.js","f3bc25b7cb260078a8ee982e8ca7b223e22b9a73a02346036e96659cba1bfc73"],
  ["test/language/statements/for-in/cptn-expr-abrupt-empty.js","345aaf256474e019d9905e8584f2086b4172a7108ddf131542c25a789f8e343d"],
  ["test/language/statements/for-in/cptn-expr-itr.js","5ed41dde44c1d59f02c3b89ed77e579fd22a2648162b3f6acf15ced11ca4c793"],
  ["test/language/statements/for-in/cptn-expr-skip-itr.js","ecc991564d53e6ebd66792df1a30512b3f1bd56c27b9b84cecab85894ec10569"],
  ["test/language/statements/for-in/cptn-expr-zero-itr.js","8028322fd7e0505f92a742d3664b35919128210cd4869006fb57140199cd45c1"],
  ["test/language/statements/for-of/cptn-decl-abrupt-empty.js","9a0f69a525bf64409ca6829281bae2e7e3694aaeb1508717ce5399a3da700a07"],
  ["test/language/statements/for-of/cptn-decl-itr.js","43cf1ed785382075a5a798cc226fd1839a44118b70e329bd1df2a2f2334b4a4c"],
  ["test/language/statements/for-of/cptn-decl-no-itr.js","7071609ec5809b4ad2c8f84d2337aa58857b97280fb355395966444ad76fe750"],
  ["test/language/statements/for-of/cptn-expr-abrupt-empty.js","a80d8457ae444669eb5f845e49d2ed6760a03c654da2aa97d2a6d852decccd54"],
  ["test/language/statements/for-of/cptn-expr-itr.js","b8e10d5b313c9edf7b9a5d3931be8a0823985a31c6170f6d84bb7d621933e3ee"],
  ["test/language/statements/for-of/cptn-expr-no-itr.js","30ffa0ed8f4a2728d2e488151e179782d46cff30f3fe37042f7843160d072d12"],
  ["test/language/statements/for/cptn-decl-expr-iter.js","77db8e690209fb72a87b3515799dd1becec7d0e8764c54b1ce45e95e9601baf9"],
  ["test/language/statements/for/cptn-decl-expr-no-iter.js","7b321b02480ab43368ed909d85558855f2537086303a1ab935e67ef2f6189f2d"],
  ["test/language/statements/for/cptn-expr-expr-iter.js","c6e07e6143f6c3dfcc6bce436e065b33e80b6cf0d4e5006aeb441064cd557f75"],
  ["test/language/statements/for/cptn-expr-expr-no-iter.js","f08275b2d80ee46a834f406206052c240fff437b2cd692a2a24b8ed6bdeab273"],
  ["test/language/statements/if/cptn-else-false-abrupt-empty.js","0e743c571551a14c432f8c2f5eb972c412aee8a037b148a4d890854c6a1f37dc"],
  ["test/language/statements/if/cptn-else-false-nrml.js","ec6e1d20257f662a0674d576ee440e7ea761986945010084bac97faffcc2a7a4"],
  ["test/language/statements/if/cptn-else-true-abrupt-empty.js","9b3ee87b1b06e94333e2e6251d595e3534e1bc9728bdb83579bb08f390cf513d"],
  ["test/language/statements/if/cptn-else-true-nrml.js","240a23b9a9fde3972e093d1aeb21b07d4128da031efbaa6c2408749be7913edc"],
  ["test/language/statements/if/cptn-empty-statement.js","db78241edb665bef78107ba1e46bbd4513d1cbaa10ff05a6baf6b0ee4007b1f2"],
  ["test/language/statements/if/cptn-no-else-false.js","c3c89d3d4c4b580dfed50a6d2ab201cf320730fdedc88329c88988f4d8e6a085"],
  ["test/language/statements/if/cptn-no-else-true-abrupt-empty.js","94b2a18de6f1eb40756f612a6e2940fc4d4981c5a4ca261f5ac034e8e3714c44"],
  ["test/language/statements/if/cptn-no-else-true-nrml.js","2dd098d9167f12a535293c7deb5ee208e6289ea1b054228e1bdf23f1f5b0fd14"],
  ["test/language/statements/labeled/cptn-break.js","cb08236a1a8f862802cb2dac13895705d35a72b6705fa83530d8f8626c01076f"],
  ["test/language/statements/labeled/cptn-nrml.js","ea13f4c384ab874d7808ada7fc88d967afe3a726092b2dc8cc05cc1a210bc3d7"],
  ["test/language/statements/switch/cptn-a-abrupt-empty.js","78c1f80d342d532028124bb1b6003d5871ef968d814ea63628c205fca2bafd63"],
  ["test/language/statements/switch/cptn-a-fall-thru-abrupt-empty.js","8a6602a78eafa7708586ec2f17ae821866b2d438118191a8e8e00ccfa1091884"],
  ["test/language/statements/switch/cptn-a-fall-thru-nrml.js","9cfa3975cdfcc75341ecf7dfd9f63ea5ac6256e726a5d1927063b0e0a494c7de"],
  ["test/language/statements/switch/cptn-abrupt-empty.js","c54a1c8216c82b443fa55ffc25bdac7728fac1e5ebae5bba9b00d39ce68ff30c"],
  ["test/language/statements/switch/cptn-b-abrupt-empty.js","3922983d17b5ff1165d711440796cfc93873e6c2f495a03b1791c71c21aafbbf"],
  ["test/language/statements/switch/cptn-b-fall-thru-abrupt-empty.js","a8b30b7ce9016ed2613ef7ab374d1a97cf059c8280dc4e130cf95bad669c7225"],
  ["test/language/statements/switch/cptn-b-fall-thru-nrml.js","b2cef9314506e72e1c3c4282d08eabc5937adb060b84e0feca4a194f9dc1a114"],
  ["test/language/statements/switch/cptn-b-final.js","c031281770ad695b4d466cad98816d49a7a99ed22a45c5e2aa4a25b853730f65"],
  ["test/language/statements/switch/cptn-dflt-abrupt-empty.js","5b59bc29c8a63bc2222cf5522ea3f5db34018777aff70b4270f45945fe64f82f"],
  ["test/language/statements/switch/cptn-dflt-b-abrupt-empty.js","7f9af37e1e6e5c4c36780c17a133fe208057a7e2c5fe681bd2424f1239e34a1a"],
  ["test/language/statements/switch/cptn-dflt-b-fall-thru-abrupt-empty.js","2e580abe7f21779c0f15ecdad133a517347704136f2561115649677530522f32"],
  ["test/language/statements/switch/cptn-dflt-b-fall-thru-nrml.js","fa2d05b9cfbd2dcf101fcdc07da9a6f8b62e3ee97d9ead18b95da42b16ad9cbb"],
  ["test/language/statements/switch/cptn-dflt-b-final.js","ec6b6e27ed2e877e5c891e9ce4a4ffe1602f6e9112df61536fc9b3739290fc50"],
  ["test/language/statements/switch/cptn-dflt-fall-thru-abrupt-empty.js","2140489f5ea665bdd9402eaa4edd1550188b22dea585ed1cfb2a0a5405f22815"],
  ["test/language/statements/switch/cptn-dflt-fall-thru-nrml.js","022c7b42e7262e41c380a87da460de9083611da9853a9caa9272d730c665a375"],
  ["test/language/statements/switch/cptn-dflt-final.js","58b6c4c407d2e78efb9127998a3dc8e815857f0e370ba496d06cb8c127158d8a"],
  ["test/language/statements/switch/cptn-no-dflt-match-abrupt-empty.js","0e9f332613b10bad29174f12cd2787017c8fcff70a75946e5704d78178c3302d"],
  ["test/language/statements/switch/cptn-no-dflt-match-fall-thru-abrupt-empty.js","de552d163ff437124534488da95ac75abcd2ffccf2bbd58557ab7f7aaf858af0"],
  ["test/language/statements/switch/cptn-no-dflt-match-fall-thru-nrml.js","b69edb93c199a4b2e4b8dc56f735395d6b0fb99ddcd677c3e5384d82d648cf86"],
  ["test/language/statements/switch/cptn-no-dflt-match-final.js","54a41bc9e986b74324fdc6b250e94d2c0039460fb8e78bb1e8c2666dc0891365"],
  ["test/language/statements/switch/cptn-no-dflt-no-match.js","e5fe4345003b20ad5a9ed928782d66cc559d356d768a0079f15955e16888b781"],
  ["test/language/statements/try/cptn-catch-empty-break.js","5aec6c9dc360bac3ce2627b51829aee82896edbe610c36009f068f8c7d21260a"],
  ["test/language/statements/try/cptn-catch-empty-continue.js","f03442980b9d65eca747697632ea7aa6516544a9c063cf5a5ff57a6f19c4c9b2"],
  ["test/language/statements/try/cptn-catch-finally-empty-break.js","17ce745690a5a4b4201699454cc8051395ae0420a40571d668aae004dffcf59b"],
  ["test/language/statements/try/cptn-catch-finally-empty-continue.js","1abc8d3032dc81e60f86d239fc99018da0f03fb382fd110b871d22a6f526f287"],
  ["test/language/statements/try/cptn-catch.js","f7de3b6dc00c3891ad10fbf4ca88a14a4be01a2b0e684c1b92e107421449c432"],
  ["test/language/statements/try/cptn-finally-empty-break.js","5304dbfc339c7c922922797b8da7499206be3804400fd4a8e1f73f8da67ecc20"],
  ["test/language/statements/try/cptn-finally-empty-continue.js","ae5c7e07f2d0d3a598d633c90d4c1993c1c895747309938743183b0ae3e7c3bd"],
  ["test/language/statements/try/cptn-finally-from-catch.js","1c9053ba0c444224b5f65a65f2746b920eb9d63cae14dc9c7c7e5dcd493644e2"],
  ["test/language/statements/try/cptn-finally-skip-catch.js","0bb64a4a5a88dd339275edd2e62b35b881f6162603b970917f55aaf2bdbbfb54"],
  ["test/language/statements/try/cptn-finally-wo-catch.js","3844e060a9048b34e23104a57b378844bf32e5da68928201ec4db35bd9894fb9"],
  ["test/language/statements/try/cptn-try.js","840c745028e71d1cf845971b7c7f231df014d3de32bd036805e88174976da155"],
  ["test/language/statements/while/cptn-abrupt-empty.js","e676d38fd1a72d464080175d65a68400b623953b7366f407047e8fad20c775a0"],
  ["test/language/statements/while/cptn-iter.js","3aeeb7e108aeed31d73496319c62d537d8de0525f7bbf3259c77ed34bfce8a32"],
  ["test/language/statements/while/cptn-no-iter.js","52c3ac99999652e3272aee32c479396bc8f12970df930a58752cd743d447baed"],
  ["test/language/statements/with/cptn-abrupt-empty.js","70306dbbbc2f57a3b104c7c039e16e9f64491461c9c8a282a6d2213690c6f804"],
  ["test/language/statements/with/cptn-nrml.js","331dcede2fe28dc88e7c44cf0e1fb4dd63f6276c2366335b9c0d21d1a2dde4f7"],
]);

export const flowProfile = p => p === "completionFlow" || p === "completionFlowSloppy";

// Only derive observations for the pinned, source-verified inputs. Keep
// the original direct eval call and the harness message evaluation.
function expectedCalls(source,path) {
  const marker = source.indexOf("---*/");
  assert.ok(marker >= 0,path);
  const body = source.slice(marker + 5);
  const snippets = [...body.matchAll(/\beval\s*\(\s*("(?:[^"\\]|\\.)*"|'(?:[^'\\]|\\.)*')\s*\)/g)]
    .map(m => m[1].slice(1,-1));
  const checks = body.split(/^[ \t]*assert\.sameValue\s*\(\s*/m).slice(1);
  assert.ok(checks.length > 0,path);
  assert.equal(snippets.length,checks.length,path);
  assert.equal(checks.length,[...body.matchAll(/\bassert\.sameValue\s*\(/g)].length,path);
  return checks.map((text,i) => {
    const probe = /^(?:eval\s*\(\s*(?:"(?:[^"\\]|\\.)*"|'(?:[^'\\]|\\.)*')\s*\)|(completion|__evaluated))\s*,\s*(undefined|true|false|null|\d+)\s*([,)])/.exec(text);
    assert.ok(probe,path);
    const [,slot,expected,next] = probe;
    const value = expected === "undefined" ? undefined : JSON.parse(expected);
    const rest = text.slice(probe[0].length).trimStart();
    let message;
    if (next === ",") {
      const quoted = /^(?:"([^"\\]*)"|'([^'\\]*)')/.exec(rest);
      if (quoted) message = (quoted[1] ?? quoted[2]) + (slot === "__evaluated" ? "undefined" : "");
    }
    return {code:snippets[i],slot,value,arity:next === "," ? 3 : 2,message};
  });
}

export const flowFor = path => hashes.has(path) ?
  (path.includes("/with/") ? "completionFlowSloppy" : "completionFlow") : undefined;

export function flowMetadata(row,profile) {
  const { path } = row;
  const digest = hashes.get(path);
  assert.ok(digest,path);
  assert.equal(row.sha256,digest,path);
  const sloppy = path.includes("/with/");
  assert.equal(profile,sloppy ? "completionFlowSloppy" : "completionFlow",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.includes,row.modes,row.harness],
    ["positive",null,sloppy ? ["noStrict"] : [],[],sloppy ? ["sloppy"] : ["sloppy","strict"],
     ["assert.js","sta.js"]],path);
}

export function flowPlan(row,source,profile) {
  flowMetadata(row,profile);
  assert.equal(createHash("sha256").update(source).digest("hex"),row.sha256,row.path);
  return {strings:true,checks:expectedCalls(source,row.path)};
}

function update(table,code,path) {
  for (const m of code.matchAll(/\bvar\s+([a-zA-Z]\w*)/g)) {
    const x = m[1];
    if (!table.has(x)) table.set(x,undefined);
    if (x === "i") {
      assert.match(code,/\bi\s*<\s*2\b/,path);
      table.set(x,/\bcontinue\b/.test(code) ? 2 : 1);
    } else if (/^count/.test(x)) {
      assert.match(code,/-=\s*1\b/,path);
      table.set(x,0);
    } else if (/^run/.test(x)) table.set(x,false);
    else if (/\bin\s*\{\s*x\s*:\s*0\s*\}/.test(code)) table.set(x,"x");
    else if (/\bof\s*\[\s*0\s*\]/.test(code)) table.set(x,0);
  }
}

export function monitorFlow(ctx,row,mode,plan) {
  const { path } = row;
  assert.ok(hashes.has(path),path);
  const globals = new Map();
  const names = new Set(plan.checks.flatMap(({code}) =>
    [...code.matchAll(/\bvar\s+([a-zA-Z]\w*)/g)].map(m => m[1])));
  for (const name of [...names,"completion","__evaluated"]) assert.equal(name in ctx,false,path);
  let index = 0;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,receiver,args) {
      const expected = plan.checks[index++];
      assert.ok(expected,path);
      const result = Reflect.apply(fn,receiver,args);
      assert.equal(result,undefined,path);
      assert.equal(args.length,expected.arity,path);
      assert.equal(args[0],expected.value,path);
      assert.equal(args[1],expected.value,path);
      if (expected.arity === 3) {
        assert.equal(typeof args[2],"string",path);
        if (expected.message !== undefined) assert.equal(args[2],expected.message,path);
      }
      if (mode === "sloppy") update(globals,expected.code,path);
      for (const name of names) {
        assert.equal(Object.hasOwn(ctx,name),globals.has(name),path);
        if (globals.has(name)) assert.equal(ctx[name],globals.get(name),path);
      }
      if (expected.slot) {
        assert.ok(Object.hasOwn(ctx,expected.slot),path);
        assert.equal(ctx[expected.slot],expected.value,path);
      }
      return result;
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(index,plan.checks.length,path);
  };
}
