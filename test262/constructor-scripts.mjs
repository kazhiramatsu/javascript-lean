// Pin string-compilation privileges to complete Script bytes and their mode profile.
// Lean checks the presence of the constructor or eval independently.
import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";

const scripts = new Map([
  ["test/built-ins/Reflect/apply/arguments-list-is-not-array-like-but-still-valid.js",["applyEffectsRest","0031010c707d0d91e5836c0b903dbd3a2e2b52eb37cafd952f02e989d03c7d43"]],
  ["test/built-ins/Function/prototype/apply/S15.3.4.3_A1_T1.js",["functionGateDynamic","4ab4a3aed7d78970648ee19bfa3422424204c53f615da8cf0edd2c04d8127b61"]],
  ["test/built-ins/Function/prototype/apply/S15.3.4.3_A8_T4.js",["functionGateDynamic","9912dae15825f62b48faeb9f5848142226c46337af7554210fb70ebcdf67aee8"]],
  ["test/built-ins/Function/prototype/apply/S15.3.4.3_A8_T5.js",["functionGateDynamic","74f9f4abe9156584f7e7dd3fed8017b95d384d0d021ee6610a2a117f8156b4b7"]],
  ["test/built-ins/Function/prototype/call/S15.3.4.4_A1_T1.js",["functionGateDynamic","4196d1c4de8ddd4673aefd1cdbb5ade6920f034ec96e491ba873c3a3deec7c81"]],
  ["test/built-ins/Function/prototype/call/S15.3.4.4_A7_T4.js",["functionGateDynamic","de7d1e744da94020dfb105b91c3b60d927fba66666422b600ecd764c1f7b4545"]],
  ["test/built-ins/Function/prototype/call/S15.3.4.4_A7_T5.js",["functionGateDynamic","d460d2cc47e11217b1c3f08823309f2a10026240eec608d9e6c2f5b2b7f26e4b"]],
  ["test/built-ins/Function/prototype/apply/S15.3.4.3_A7_T1.js",["forwardArguments","549b8bf6dea414bad2307134461d42734ef16647a8c9ebecf40c77ef53fc9ec8"]],
  ["test/built-ins/Function/prototype/apply/S15.3.4.3_A7_T10.js",["forwardArguments","388c4ec179176b25da8420191c26a05984c21b33e820781c5f61a045874400c7"]],
  ["test/built-ins/Function/prototype/apply/S15.3.4.3_A7_T2.js",["forwardArguments","5d914d18c37bde60b2aaa234a2262d7c49d681f359c6fb3cba4a5c720ff9ab37"]],
  ["test/built-ins/Function/prototype/apply/S15.3.4.3_A7_T3.js",["forwardArguments","1394a5f25be4a891437a6751f962c2d1f092fec1a8e0db7bc2155ffa03b4915d"]],
  ["test/built-ins/Function/prototype/apply/S15.3.4.3_A7_T4.js",["forwardArguments","543a199eb3c386cf03f264d4080d90a0c2df9f6d010b864d3c3db8b459e639f1"]],
  ["test/built-ins/Function/prototype/apply/S15.3.4.3_A7_T5.js",["forwardArguments","2619b7381ecff51cde122c41e85059bd9bb3d98b6612d116598da3c919ab27f3"]],
  ["test/built-ins/Function/prototype/apply/S15.3.4.3_A7_T6.js",["forwardArguments","78a2659fd5dee0ecf1654262853cb2a6be791519913903f709fce5688ff9cbff"]],
  ["test/built-ins/Function/prototype/apply/S15.3.4.3_A7_T7.js",["forwardArguments","6770c8084716e57b760f763637941879231f17abd3a4391114375bb9e51fd744"]],
  ["test/built-ins/Function/prototype/apply/S15.3.4.3_A7_T8.js",["forwardArguments","70477ab163963e53379e96b99ea8da531693c7326c4061e9deb90d3e7b796b30"]],
  ["test/built-ins/Function/prototype/apply/S15.3.4.3_A7_T9.js",["forwardArguments","4d6e20adaa9e62749ed8897e43ecf62d39ffa8a33cd19c1f1a38170dfc1e5be8"]],
  ["test/built-ins/Function/prototype/call/S15.3.4.4_A6_T1.js",["forwardArguments","dc35c13be9a19f49d5cecfaab850cd3fd79ac3320d2ac1628f8b10b82b09b14a"]],
  ["test/built-ins/Function/prototype/call/S15.3.4.4_A6_T10.js",["forwardArguments","99e7776da5d6f3f71d773160353fb96790b1efde1de353c84b57ed4d50696615"]],
  ["test/built-ins/Function/prototype/call/S15.3.4.4_A6_T2.js",["forwardArguments","157de2fbd12faf92e3b8dff04a4e9a9a857e3f78cfe36980b50e07f111fce45b"]],
  ["test/built-ins/Function/prototype/call/S15.3.4.4_A6_T3.js",["forwardArguments","33c133fd6b03fc78e30c8e6399b32056f120baf208c7b534052d41563fe3302f"]],
  ["test/built-ins/Function/prototype/call/S15.3.4.4_A6_T4.js",["forwardArguments","857e28787d2cdff3a2c2b83fa2b6f50660276045e5a4855eaf45c1ae2f5cee9f"]],
  ["test/built-ins/Function/prototype/call/S15.3.4.4_A6_T5.js",["forwardArguments","15638acc8b2a5a801d24ed1632948ff2093618a91081bc59cc4c33b0f43878dc"]],
  ["test/built-ins/Function/prototype/call/S15.3.4.4_A6_T6.js",["forwardArguments","70109b0d692a40958c28533009acc3ee195c4e047baa24d337c31effcf334e46"]],
  ["test/built-ins/Function/prototype/call/S15.3.4.4_A6_T7.js",["forwardArguments","614be4b8d216edd6d7b24b1f9b352d9a7769c3d36a1c566d2a2280d0dba58407"]],
  ["test/built-ins/Function/prototype/call/S15.3.4.4_A6_T8.js",["forwardArguments","a0ad84650f974985d05ad271a3393f4c37ea4dbb817a30c629b05ec8cae4d9ec"]],
  ["test/built-ins/Function/prototype/call/S15.3.4.4_A6_T9.js",["forwardArguments","d2e730f24592f97520815e1891f52ce7ea143e585f7730bcf4fbc30033b51223"]],
  ["test/built-ins/Object/seal/seal-arrowfunction.js",["freshSealDynamic","4dd7bb817c696b6d66d9e2d6dcebcb978867ccc0fddbf48c0b628563d95d041b"]],
  ["test/built-ins/Object/seal/seal-asyncarrowfunction.js",["freshSealDynamic","48f7230da8535634b556e62f6572c8815ece7fd64451f9de3385ddd4c776f7d6"]],
  ["test/built-ins/Object/seal/seal-asyncfunction.js",["freshSealDynamic","a95f0c51d33b4e89ca6e7e7b3defa42ecbee2804ca547707230935a36782351d"]],
  ["test/built-ins/Object/seal/seal-asyncgeneratorfunction.js",["freshSealDynamic","1cc1943dbab77f7620b62253343b46d26f7464094d200b6cb9a1abcca791a9c2"]],
  ["test/built-ins/Object/seal/seal-function.js",["freshSealDynamic","ed3208f9066908c64f2966f3da996965499e4915c4d21790555c596de67933b1"]],
  ["test/built-ins/Object/seal/seal-generatorfunction.js",["freshSealDynamic","90a89f92c865fb8b50ce1d8ca7b81806324ca7302d02452ed07b346dea577cec"]],
  ["test/built-ins/Function/prototype/apply/S15.3.4.3_A3_T1.js",["forwardReceiverDynamic","776d67a8003622de65f6477161ba74ea3e362b445c415e1a3755b0bf33faa36a"]],
  ["test/built-ins/Function/prototype/apply/S15.3.4.3_A3_T2.js",["forwardReceiverDynamic","57bae3fa6dd342c53c5b0650e0be6c1f256d361218b164f63a1e5c29ea5c7503"]],
  ["test/built-ins/Function/prototype/apply/S15.3.4.3_A3_T3.js",["forwardReceiverDynamic","812972e98d88aebcf6ca4f0eaa089e730382d5a3fe61048cb6cf298a97dda8d7"]],
  ["test/built-ins/Function/prototype/apply/S15.3.4.3_A3_T4.js",["forwardReceiverDynamic","83ceec7fb8e2b8cb6e17187f34b240146ffb28f466fa3488910a55570de4feca"]],
  ["test/built-ins/Function/prototype/apply/S15.3.4.3_A3_T5.js",["forwardReceiverDynamic","1c16a53fad060e9d99d583e001ad4b37ed0bb1457b90b4ef94c2a8b6ce81a352"]],
  ["test/built-ins/Function/prototype/apply/S15.3.4.3_A3_T7.js",["forwardReceiverDynamic","95cd7b2618d234e0aba0444c84fbcc0c9b9cbeb73b4e9306f66509dd1c01096a"]],
  ["test/built-ins/Function/prototype/apply/S15.3.4.3_A3_T9.js",["forwardReceiverDynamic","4ec0d33fbde13c1846f1dd7c6fd2d5b35217423561c324ae09b26792a3530815"]],
  ["test/built-ins/Function/prototype/apply/S15.3.4.3_A5_T1.js",["forwardReceiverDynamic","b33e0b10e98c855806019c44fb30ca9cecab1673010f6d4ed244fd7155b7902e"]],
  ["test/built-ins/Function/prototype/apply/S15.3.4.3_A5_T2.js",["forwardReceiverDynamic","40f6f1e41ab83a32eb05e00abb701cf4293f01ced502e7d5753f23ad8c4cd05d"]],
  ["test/built-ins/Function/prototype/apply/S15.3.4.3_A5_T7.js",["forwardReceiverDynamic","91ed913331e73ab4b97abd67b9a256cde59f62620542223e80ca44701aa13e14"]],
  ["test/built-ins/Function/prototype/apply/S15.3.4.3_A5_T8.js",["forwardReceiverDynamic","91e035032e2b8f9be41320f49983402e07e976e10bec9e96b400a96e4e0e86bf"]],
  ["test/built-ins/Function/prototype/call/S15.3.4.4_A3_T1.js",["forwardReceiverDynamic","1182a257013346365b4d72ef96b995fadcdb3fd50d91e9967422db9682a0385b"]],
  ["test/built-ins/Function/prototype/call/S15.3.4.4_A3_T2.js",["forwardReceiverDynamic","1fc9514f6ae930da4dc8ed4ab31f9822b64c48d8eb3768e46423ae209bea8865"]],
  ["test/built-ins/Function/prototype/call/S15.3.4.4_A3_T3.js",["forwardReceiverDynamic","8094db7e55ea93d836e4744ba6830f09ee01f839d14a490157f84ce94f4b59f3"]],
  ["test/built-ins/Function/prototype/call/S15.3.4.4_A3_T4.js",["forwardReceiverDynamic","56d94b4149f9aceb570586ea89ae57ee7f922eadb472ee35e90ccfd2eacbe562"]],
  ["test/built-ins/Function/prototype/call/S15.3.4.4_A3_T5.js",["forwardReceiverDynamic","7c4ee263314f53b519f8450eefcec58070f8e66a8ca392f16a3b38d7c3d88ca6"]],
  ["test/built-ins/Function/prototype/call/S15.3.4.4_A3_T7.js",["forwardReceiverDynamic","74b3500371f37975f15a6734b7bb98416f45ea1b25005ecc6a1732fed8b5f5ea"]],
  ["test/built-ins/Function/prototype/call/S15.3.4.4_A3_T9.js",["forwardReceiverDynamic","97341c73146ccd8336b7e5c8824cf2915812b0cc4fff36cc730defc0e244fb58"]],
  ["test/built-ins/Function/prototype/call/S15.3.4.4_A5_T1.js",["forwardReceiverDynamic","f7d7fb0530302ea19b7bfe07f2553692bb13309539fe234248deccbc105d21cf"]],
  ["test/built-ins/Function/prototype/call/S15.3.4.4_A5_T2.js",["forwardReceiverDynamic","b6c306352b2f9a4559c74698a095b0883e7b4609e5d7d9fe0aa48cd51fea3db6"]],
  ["test/built-ins/Function/prototype/call/S15.3.4.4_A5_T7.js",["forwardReceiverDynamic","96c8fbaa72d2f82787bf8dfcc35398d446dff28d9795c5b5a130d93fbd17a863"]],
  ["test/built-ins/Function/prototype/call/S15.3.4.4_A5_T8.js",["forwardReceiverDynamic","8bc737f7d4a407ff299e1354f8f9883a017a9ae350abd93ed261e8d2e97333cf"]],
  ["test/built-ins/Function/prototype/apply/S15.3.4.3_A3_T10.js",["forwardReceiverDynamicSloppy","6dffd45b707d1e6e1d61be0535a1b9ad78d6440b2914b87d1f7a84addea490a3"]],
  ["test/built-ins/Function/prototype/call/S15.3.4.4_A3_T10.js",["forwardReceiverDynamicSloppy","d52e78afd708837f251cf4766ef57a2736291729f8ffc9bc8f5eb28df9d4d31e"]],
]);

const allowed = new Set(Array.from(scripts.values(), ([profile]) => profile));
export const compileProfile = profile => allowed.has(profile);

export function constructorScript(row,profile,source) {
  if (!compileProfile(profile)) return false;
  const { path } = row;
  assert.deepEqual(scripts.get(path),[profile,row.sha256],path);
  assert.equal(sha256(source),row.sha256,path);
  return true;
}
