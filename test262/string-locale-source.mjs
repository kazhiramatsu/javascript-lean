import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";

const records = new Map([
  ["test/built-ins/String/prototype/toLocaleLowerCase/Final_Sigma_U180E.js",
    ["stringLocaleUnicode","5275aec19f97c5a72cdadc464b7467d073c07b4141c70be211ec5fb76f650381"]],
  ["test/built-ins/String/prototype/toLocaleLowerCase/special_casing.js",
    ["stringLocaleUnicode","0fd7fed61c2b59252ad69f9f5d13ad46ce7802d93f9b69a241adeea0423747e4"]],
  ["test/built-ins/String/prototype/toLocaleLowerCase/special_casing_conditional.js",
    ["stringLocaleUnicode","799c54133365d12ed50cd54f76cccc8fcfd1fc08c560e116e8f6c25118e1005e"]],
  ["test/built-ins/String/prototype/toLocaleLowerCase/supplementary_plane.js",
    ["stringLocaleUnicode","a7a3ba936284aeda93738bf487644414c4403104510bdf0fabe3cd470a353d4e"]],
  ["test/built-ins/String/prototype/toLocaleUpperCase/special_casing.js",
    ["stringLocaleUnicode","d22c86917ce9c75d6973549125e1a8fb59acf61c36d646de5018e76ff3958e98"]],
  ["test/built-ins/String/prototype/toLocaleUpperCase/supplementary_plane.js",
    ["stringLocaleUnicode","6b9ea28edb7d84cc1ca5887c024f3117418975a3791702370d1c7f32d999de08"]],
  ["test/built-ins/String/prototype/toLocaleLowerCase/S15.5.4.17_A1_T1.js",
    ["stringLocaleLegacy","09b6a5e7d91851aa0e33c542288008e962656d3eafc83f8f6d39e62040a28327"]],
  ["test/built-ins/String/prototype/toLocaleLowerCase/S15.5.4.17_A1_T10.js",
    ["stringLocaleLegacy","6bdaf3007dae88d7c10669d5c61064d5bdbfd2b49e2aaec1c162791fc9f4cb4e"]],
  ["test/built-ins/String/prototype/toLocaleLowerCase/S15.5.4.17_A1_T2.js",
    ["stringLocaleLegacy","813c2c2d6eca76b524dc734f40d0869102d8165219114e71980ff3954b101f7e"]],
  ["test/built-ins/String/prototype/toLocaleLowerCase/S15.5.4.17_A1_T5.js",
    ["stringLocaleLegacy","f06bf206396e517aeb14f152b050b43b4c7bea44ff6b36892dba80d3d7923ede"]],
  ["test/built-ins/String/prototype/toLocaleLowerCase/S15.5.4.17_A1_T6.js",
    ["stringLocaleLegacy","231ffef4496f900170337b49bca99587a20b8e6e5928f66edc13196e8a7b2d41"]],
  ["test/built-ins/String/prototype/toLocaleLowerCase/S15.5.4.17_A1_T7.js",
    ["stringLocaleLegacy","7b5a885816420bf823f50c3e3372a77b6b421be23bcf0e75ce8453f356ff0dd0"]],
  ["test/built-ins/String/prototype/toLocaleLowerCase/S15.5.4.17_A1_T8.js",
    ["stringLocaleLegacy","6f970913da15e359b4a614396ef350d6b654db68d704d275ef7880b7a1e6273b"]],
  ["test/built-ins/String/prototype/toLocaleLowerCase/S15.5.4.17_A2_T1.js",
    ["stringLocaleLegacy","af5f2336003b9fff29a8cb35a232d7eab9e6c20ad3b6c2b18b715377d2896980"]],
  ["test/built-ins/String/prototype/toLocaleUpperCase/S15.5.4.19_A1_T1.js",
    ["stringLocaleLegacy","86ab17b8b7a32076eb73b8450e104c8648f83073f0428a96aa83f91214a5205b"]],
  ["test/built-ins/String/prototype/toLocaleUpperCase/S15.5.4.19_A1_T10.js",
    ["stringLocaleLegacy","d10b54c28364f6ce1684cf32f05be77b4a781122856e658180f39c34666d0771"]],
  ["test/built-ins/String/prototype/toLocaleUpperCase/S15.5.4.19_A1_T2.js",
    ["stringLocaleLegacy","c02ba29de4ff7b98d27c16ed60d3d3a841ab39f973f1bae34e1a0840967de3e8"]],
  ["test/built-ins/String/prototype/toLocaleUpperCase/S15.5.4.19_A1_T5.js",
    ["stringLocaleLegacy","17849ea80afc597602568a732faa7c847993fe03cff395fc5853314bc09f797a"]],
  ["test/built-ins/String/prototype/toLocaleUpperCase/S15.5.4.19_A1_T6.js",
    ["stringLocaleLegacy","ba44578de9dc2760a5df86fda875c381e77cd4ecfe88667823a49bf61bd8f715"]],
  ["test/built-ins/String/prototype/toLocaleUpperCase/S15.5.4.19_A1_T7.js",
    ["stringLocaleLegacy","00cbe438e2ba95a405aafd5f17c07af6cd4bc6eb21b08bf84c48823fd06bd43c"]],
  ["test/built-ins/String/prototype/toLocaleUpperCase/S15.5.4.19_A1_T8.js",
    ["stringLocaleLegacy","05cfeeee241bffa15c53017f661d65ec3e674f056a700c8c266b5ceb7616a426"]],
  ["test/built-ins/String/prototype/toLocaleUpperCase/S15.5.4.19_A2_T1.js",
    ["stringLocaleLegacy","a48307e45cdf75d97c64b5422e94bdfb2a0f4ee2ed1a4de97020ab7105e14ac0"]],
  ["test/built-ins/String/prototype/toLocaleLowerCase/S15.5.4.17_A1_T11.js",
    ["stringLocaleFields","2441e6da23a13bac4a109562e6583a77d91cedf30ba60adf1be29972a14675f7"]],
  ["test/built-ins/String/prototype/toLocaleLowerCase/S15.5.4.17_A1_T4.js",
    ["stringLocaleFields","68dca9cfecae8503a1d1501158e858af18248077127313813fdb3aeac1b42550"]],
  ["test/built-ins/String/prototype/toLocaleLowerCase/S15.5.4.17_A1_T9.js",
    ["stringLocaleFields","0ecee27d577a2acbf8bf86c35c6085c9075db85c8d3ccee9db0b470624379e99"]],
  ["test/built-ins/String/prototype/toLocaleUpperCase/S15.5.4.19_A1_T11.js",
    ["stringLocaleFields","e063af0db1086be9a63853e257151cb47f165235683a319da0572cecb21c1878"]],
  ["test/built-ins/String/prototype/toLocaleUpperCase/S15.5.4.19_A1_T4.js",
    ["stringLocaleFields","985c988e99e5c802633ea426d0e179f2642f8f3798896e14ba77de023a51a0a6"]],
  ["test/built-ins/String/prototype/toLocaleUpperCase/S15.5.4.19_A1_T9.js",
    ["stringLocaleFields","f088725ddc437fc3e65503b30dc510ea359c3b73236df42b009c1e7b2fb55f69"]],
  ["test/built-ins/String/prototype/toLocaleLowerCase/S15.5.4.17_A1_T12.js",
    ["stringLocaleFallback","ea271248f22ffafdb0879a6495a580df590c499b27291ce7ebbc9c0813c9e9b7"]],
  ["test/built-ins/String/prototype/toLocaleLowerCase/S15.5.4.17_A1_T13.js",
    ["stringLocaleFallback","ede7735099e7c5a2ab891edc5a96b789503a1c8e9329f0ef2f6ab5ad2947c30d"]],
  ["test/built-ins/String/prototype/toLocaleUpperCase/S15.5.4.19_A1_T12.js",
    ["stringLocaleFallback","00e889dfe17aa5273a0c2fbd6a011148bdfaa55246e0f8879804651df76c7a04"]],
  ["test/built-ins/String/prototype/toLocaleUpperCase/S15.5.4.19_A1_T13.js",
    ["stringLocaleFallback","7eb5f92cd36849833f1e50aa3dedb9228474b3df5acdff0fcadcf629a2bfd971"]],
  ["test/built-ins/String/prototype/toLocaleLowerCase/S15.5.4.17_A1_T3.js",
    ["stringLocaleEval","da9d01ada111dff73f5c05171c02aa8bc41da362dc8af5d4bcfdc9b916bf81c8"]],
  ["test/built-ins/String/prototype/toLocaleUpperCase/S15.5.4.19_A1_T3.js",
    ["stringLocaleEval","bcb8ad159ac00a9cfbcc7ae45f03c0753e075efccdc8e58dbca3a1da4d78285b"]],
]);
export function localeCaseSite(path) {
  return records.get(path)?.[0];
}
export const localeCaseProfile = profile => ["stringLocaleLegacy","stringLocaleFields","stringLocaleFallback","stringLocaleEval"].includes(profile);

export function localeCaseMetadata(row,profile) {
  const {path} = row;
  assert.deepEqual(records.get(path),[profile,row.sha256],path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],path.endsWith("/Final_Sigma_U180E.js") ? ["u180e"] : [],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

// Only two pinned originals contain direct eval. Their literal bodies
// are checked by StringLocaleEval and the helper scripts are pinned here.
export function localeCaseStrings(row,profile,source,harness) {
  localeCaseMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  if (profile !== "stringLocaleEval") return false;
  assert.equal(sha256(harness.get("assert.js")),"206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48",row.path);
  assert.equal(sha256(harness.get("sta.js")),"1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35",row.path);
  return true;
}
