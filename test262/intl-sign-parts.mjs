import {signMetadata,preflightIntlSign,traceIntlSign} from "./intl-sign.mjs";

const files = new Map([
  ["test/intl402/NumberFormat/prototype/formatToParts/signDisplay-currency-de-DE.js","2f237ddf3c769610e2df6185bf237648cc8711b84651491ec008b9e768e4be55"],
  ["test/intl402/NumberFormat/prototype/formatToParts/signDisplay-currency-en-US.js","8498f61c3307b558a7f0eb8bcb74e2cab2647bc6839c156c9c8464f4cb96f867"],
  ["test/intl402/NumberFormat/prototype/formatToParts/signDisplay-currency-ja-JP.js","07322351a3748ba64e54b791e0f990b7028746ffe65649045e5c181fbd3ef1e0"],
  ["test/intl402/NumberFormat/prototype/formatToParts/signDisplay-currency-ko-KR.js","fdc805666c158fb35e0b225b2679ba82e37f638bf63f1e5df2ed40d6efca63e7"],
  ["test/intl402/NumberFormat/prototype/formatToParts/signDisplay-currency-zh-TW.js","d4e4f46e139e655233d169be1b3a0d8956e0f288ffdf59226dca115db3f54b93"],
  ["test/intl402/NumberFormat/prototype/formatToParts/signDisplay-de-DE.js","ba8637f1bdb72066c909e49ea82c430b1ebf0e863ef84e45ed8a792fd1e0fdaa"],
  ["test/intl402/NumberFormat/prototype/formatToParts/signDisplay-en-US.js","2c9cba6e6613fda145bc6eab60eb0d4993037103100fa29a2161b4209bc33b40"],
  ["test/intl402/NumberFormat/prototype/formatToParts/signDisplay-ja-JP.js","11333b15b7f3880846e969a59b2b25ebb3bcad1f883da3047c1e3b033530ae2c"],
  ["test/intl402/NumberFormat/prototype/formatToParts/signDisplay-ko-KR.js","2fdb0d383cf70a849ea060af121156418e7594d5f2afac6ade91ba674b2b6144"],
  ["test/intl402/NumberFormat/prototype/formatToParts/signDisplay-negative-currency-de-DE.js","fe40a739053b93573fa9fc102263a3671d73ba97342fe37beac95293c65584eb"],
  ["test/intl402/NumberFormat/prototype/formatToParts/signDisplay-negative-currency-en-US.js","adcf6fbe12c0c23879120600f9659b24640e491e0a6cf0ac5e6ddf294393666b"],
  ["test/intl402/NumberFormat/prototype/formatToParts/signDisplay-negative-currency-ja-JP.js","ebbc3ee0ed297819e37945ad71b7dad282e4d16904f8bf2e7f93226f10399995"],
  ["test/intl402/NumberFormat/prototype/formatToParts/signDisplay-negative-currency-ko-KR.js","b72dd9e1790cd98f5136b7dc916b53c9e9754e5d3793fe5354b7496a1e6a9345"],
  ["test/intl402/NumberFormat/prototype/formatToParts/signDisplay-negative-currency-zh-TW.js","4599ae06403a7d780ff77199004cd9bd3a5a9cee9a31d2f0c561a327e55e2e07"],
  ["test/intl402/NumberFormat/prototype/formatToParts/signDisplay-negative-de-DE.js","81439657e3d1f35ed2e4a4fb821935413a8b6f08ec8f7ec5f31d0dca14546c0b"],
  ["test/intl402/NumberFormat/prototype/formatToParts/signDisplay-negative-en-US.js","6040fc8ba043685d6aded3297ae4ee845889e6c63de2b47443d8feb2c8a01d24"],
  ["test/intl402/NumberFormat/prototype/formatToParts/signDisplay-negative-ja-JP.js","4d9861542ca4f65dc05fb7e392adac82335337d01086377c0db3d12fdb316bcb"],
  ["test/intl402/NumberFormat/prototype/formatToParts/signDisplay-negative-ko-KR.js","1dcdc86dc76719df1f3522ed85650072676925de93ef19fa96e1b50c60395259"],
  ["test/intl402/NumberFormat/prototype/formatToParts/signDisplay-negative-zh-TW.js","6c7d3559a221f83b2d5ee4db19273b270559eac831e412ef91e610503487c047"],
  ["test/intl402/NumberFormat/prototype/formatToParts/signDisplay-zh-TW.js","2a061608f0e88f1002c55e52b94e99dfcf8c37cdb2c3f7f6f2b916de6af600dc"]
]);

export const intlSignPartsSite = path => files.has(path);
export const intlSignPartsMetadata = (row,profile) => signMetadata(row,profile,files,"intlSignParts");
export const preflightIntlSignParts = preflightIntlSign;
export const traceIntlSignParts = (ctx,script,path) => traceIntlSign(ctx,script,path,true);
