// Pin string-compilation privileges to complete Script bytes and their mode profile.
// Lean checks the presence of the constructor or eval independently.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { bracedInputs, bracedProfile } from "./unicode-braced.mjs";
import { splitEvalInputs } from "./string-split-eval.mjs";
import { sha256 } from "./inventory.mjs";

const scripts = new Map([
  ["test/annexB/built-ins/Function/createdynfn-html-close-comment-body.js",["annexDynamicComment","c258bace5084240a9c72c7f9e7b348c0e4776bb1a4ce72142010c4892ebbff7c"]],
  ["test/annexB/built-ins/Function/createdynfn-html-close-comment-params.js",["annexDynamicComment","5abd79ec3c0879f8919046854332731bc71360c1fa77d2d82228fbbc59a6770b"]],
  ["test/annexB/built-ins/Function/createdynfn-html-open-comment-body.js",["annexDynamicComment","def835fc7c068e6a0546bf0e84a83fe2758295dc45e77140aa551278f1bff38e"]],
  ["test/annexB/built-ins/Function/createdynfn-html-open-comment-params.js",["annexDynamicComment","0fe73f31f4e41f3b686e01ef067cfb66092d170b2a3414891b44de611708e176"]],
  ["test/annexB/built-ins/Function/createdynfn-no-line-terminator-html-close-comment-body.js",["annexDynamicComment","6146dc0af3bbd5514708b42a5d11c6456e0863ac45f869136db5ed5bf3fcdcac"]],
  ["test/annexB/built-ins/Function/createdynfn-no-line-terminator-html-close-comment-params.js",["annexDynamicComment","c2139dbe42342f3362d21c5bc3b2d14800c5644b75dc93952d68553f4d599fa0"]],
  ["test/staging/sm/RegExp/unicode-braced.js",["regExpBraced","2b147b9784c0818c30aebf65af02898dd5adb330a87d0097deb09564a53e8d75"]],
  ["test/staging/sm/RegExp/unicode-class-braced.js",["regExpBraced","5499704c0db7568909ce1d55e2d8f2d18b9e18fdf6f4d6eff7be271116d3a8c8"]],
  ["test/staging/sm/String/unicode-braced.js",["stringBraced","8c53e10a53448a4026e721b49cb35775c399f010e32d2a53b35deac116124722"]],
  ["test/staging/sm/String/split-xregexp.js",["stringSplitEval","ed619de2714425b88ce69a9fdab0d0dcb3b0e89e5d28d6411eb6058543215f56"]],
  ["test/staging/sm/RegExp/instance-property-storage-introspection.js",["regExpInstanceStorage","526ebc379874ba84dd085fc24e4621ed3f866955f981df72e76b797260316b5c"]],
  ["test/language/expressions/import.meta/syntax/goal-async-function-params-or-body.js",["generatorGoal","cbe2b1c3d4517a3990bd56a420cb7125195adda746591a544e8b4a82a71e27a0"]],
  ["test/language/expressions/import.meta/syntax/goal-function-params-or-body.js",["generatorGoal","0f0f10d06669f27d6fa67c55415952d892e82cf7037c79f0b74a755289f17bbb"]],
  ["test/language/expressions/import.meta/syntax/goal-async-generator-params-or-body.js",["generatorGoal","c89ed59d66c4c85396d1da2fa9c0f3d34f6392dd296226c28f58ce32521ddea6"]],
  ["test/language/expressions/import.meta/syntax/goal-generator-params-or-body.js",["generatorGoal","0a24c4839d48c07a64e6c8cb0dfc9d7747d4cc5542c691bd559abc227de07f53"]],
  ["test/built-ins/GeneratorFunction/instance-yield-expr-in-param.js",["generatorGoal","d85bb72eb98c02bc8cb2ac618d7ea8cdaec79df640e6d24daf5a254b0dfb5f5b"]],
  ["test/built-ins/GeneratorFunction/is-a-constructor.js",["generatorGoalIntrinsic","97dc21864112f2e61d38eff7e253b945786d460675ec5ed07b3ddc77fc8757a9"]],
  ["test/built-ins/Object/getOwnPropertyDescriptor/15.2.3.3-4-187.js",["functionDescriptorDynamic","4460ef42b4eddcb4a64ca4c6d8a4ee5ecadbf45e50478c7bddd91cb3809b7e66"]],
  ["test/built-ins/Object/getOwnPropertyDescriptor/15.2.3.3-4-188.js",["functionDescriptorDynamic","b359b6bd65f15bb8f45bd8f063668c1b9798e3ad80f4231f5444ddbe7b27ef3c"]],
  ["test/built-ins/Function/is-a-constructor.js",["globalDynamicConstructor","9ae83534bebf2eaf85c7d804386ba92656af3d9c9f82240cec086e283d811ea8"]],
  ["test/built-ins/Function/15.3.2.1-10-6gs.js",["dynamicFormals","65f19e5b986f34401d1185edfc8ed2d18f0ee4606a7c709c4fb1ec7e60d781a9"]],
  ["test/built-ins/Function/15.3.2.1-11-1-s.js",["dynamicFormals","0f04348d109c895c067024df960b868bcdbd0cc61c8c12651dc4843fa648eedf"]],
  ["test/built-ins/Function/15.3.2.1-11-1.js",["dynamicFormals","adf6d2ae368b5c49e3c5e08c334383af60cc90bbb5ebe4b6eb770cac76f2db8a"]],
  ["test/built-ins/Function/15.3.2.1-11-2-s.js",["dynamicFormals","094bb020ce154bc34192855342136badec91594b7c22f5541ad7cafa765b1eea"]],
  ["test/built-ins/Function/15.3.2.1-11-3-s.js",["dynamicFormals","06c10eb321c764889d607c326b824f6fd2f818942ce57c1ba05ed98322d105ea"]],
  ["test/built-ins/Function/15.3.2.1-11-3.js",["dynamicFormals","8cfe951f639203f37b25fc42617562e7cb496ec4db910fbcc9f3ff0054a5eca9"]],
  ["test/built-ins/Function/15.3.2.1-11-4-s.js",["dynamicFormals","680fb83202d7ff828cc08b96b673b65cf9d6ec9d0063733d6ca7b34c9f2cf82b"]],
  ["test/built-ins/Function/15.3.2.1-11-5-s.js",["dynamicFormals","07ff29e0033c729dd043c7602432515d3af2a4317d7a543ed4d8901e08169e18"]],
  ["test/built-ins/Function/15.3.2.1-11-5.js",["dynamicFormals","cf1233fcaecb69c13b5f6bc927ec9730084061fe4723d4cea605253721737793"]],
  ["test/built-ins/Function/15.3.2.1-11-6-s.js",["dynamicFormals","c569c95a0299d73a5d3c43d0da011b7de7c7375a16a66778e0f78f02e0174527"]],
  ["test/built-ins/Function/15.3.2.1-11-7-s.js",["dynamicFormals","bc484ea9fdd4c8cd31bf085a417d86338a0acf37894dad7b2d158f41604afc88"]],
  ["test/built-ins/Function/15.3.2.1-11-8-s.js",["dynamicFormals","21d656be99252ac2a0dcced823e2bf78e8e3746405073614f66c9f0e767fc03f"]],
  ["test/built-ins/Function/15.3.2.1-11-9-s.js",["dynamicFormals","f795f13df7423eb03b5e95a43aa611f3be00dc66c76a9efde81a31053f5cdb4e"]],
  ["test/built-ins/Function/StrictFunction_reservedwords_with.js",["dynamicFormals","32c00ed5c8601ada64f71f65e592b0e886ff1f81b29db949c5d27ce2ec9c2333"]],
  ["test/built-ins/Function/15.3.5.4_2-11gs.js",["strictCallerEval","d0c98863bd7b884733ddccff220eeb9149f8004aac8789a863ee0e1d9df80b02"]],
  ["test/built-ins/Function/15.3.5.4_2-13gs.js",["strictCallerEval","0a1a3c08ad56924092af405bcb85e95e01e0e576749dd60194871ee8ee8eee9d"]],
  ["test/built-ins/Function/15.3.5.4_2-7gs.js",["strictCallerEval","82a43a0e9bf4d85b40d1bd600fc89a5a23d7ae0fca41c646f39963c98b2e1146"]],
  ["test/built-ins/Function/15.3.5.4_2-9gs.js",["strictCallerEval","314c2b2a9719acd6634244b9fb5618967729474c3f82dbfada512e7acaf5fc86"]],
  ["test/built-ins/Function/length/S15.3.5.1_A1_T1.js",["dynamicLength","173facc6342c10c557a7d7afccc31281bb9af84276796e044f1c9d1488ce864e"]],
  ["test/built-ins/Function/length/S15.3.5.1_A1_T2.js",["dynamicLength","a1756700c2764e44dbdcccb2011702fec5b41300a83fa31ced2ad98e6035263f"]],
  ["test/built-ins/Function/length/S15.3.5.1_A1_T3.js",["dynamicLength","1b0211595c7d5031fbcb51f1bfeb3270238e4664b18c36df8852fbf945ea9e17"]],
  ["test/built-ins/Function/length/S15.3.5.1_A2_T1.js",["dynamicLength","7de2a7ff0ad908afbddd61189670f3c1510e35d59c3c935ee285928711c00a69"]],
  ["test/built-ins/Function/length/S15.3.5.1_A2_T2.js",["dynamicLength","ef5cab0258b5221e7d55bf98c0e9557fb4ea0c2ba4fb9588a1e2fc2eadf30d76"]],
  ["test/built-ins/Function/length/S15.3.5.1_A2_T3.js",["dynamicLength","b4a61450c0491859af88f6c81b3c87ccf25b3fa5f805d0bbab73f38dbedf1e2b"]],
  ["test/built-ins/Function/length/S15.3.5.1_A4_T1.js",["dynamicLength","6604f534be4e75677e19abc7d18163b1d18389df100008e2d6645270a45d0d2d"]],
  ["test/built-ins/Function/length/S15.3.5.1_A4_T2.js",["dynamicLength","fd54df2e454877a6824aec0b5df01dc7343621ff3c7c5fdebececdabc941b220"]],
  ["test/built-ins/Function/length/S15.3.5.1_A4_T3.js",["dynamicLength","171be55eb6d47767bb9cca4912936cd691372c4e529bd7a815024124ccc120e0"]],
  ["test/built-ins/Function/length/S15.3.5.1_A3_T1.js",["dynamicLengthHelper","14c9da769e0ddbee03492878997c4789d9c734f890a36d62b1d00b4893a11a0c"]],
  ["test/built-ins/Function/length/S15.3.5.1_A3_T2.js",["dynamicLengthHelper","6660cd775b6137849666a78e76aabbc863716eaef29f044e13e4ecaddee15e8e"]],
  ["test/built-ins/Function/length/S15.3.5.1_A3_T3.js",["dynamicLengthHelper","1a7ebb1bc801f002cb80a2147edd251184ace70d65dc7dd1400ac3db03750afe"]],
  ["test/built-ins/Function/prototype/S15.3.5.2_A1_T1.js",["dynamicLengthHelper","839078feb52b108b88db26b9665389bcd3a5ce16d1c839d6cb98c67ba05bda53"]],
  ["test/built-ins/Function/prototype/S15.3.5.2_A1_T2.js",["dynamicLengthHelper","c58d9f9577d2c7ffb0e80dd10819098b45a511b7641e2559364f2b1bf0d03b19"]],
  ["test/built-ins/Function/S15.3.2.1_A1_T1.js",["dynamicFunction","3f785032fa741e02ceea3d3dedeed25b718592807ae12967c432ca3d0c74d161"]],
  ["test/built-ins/Function/S15.3.2.1_A1_T10.js",["dynamicFunction","070c4b4a8d716be6c4876b00bb061a84b92dabfbc6ce7e6cd487d488a686231a"]],
  ["test/built-ins/Function/S15.3.2.1_A1_T11.js",["dynamicFunction","9ec34a42e5b28fec0b7c0914f6d066687503a6f3c54ac901c29468ac5f3ad6ee"]],
  ["test/built-ins/Function/S15.3.2.1_A1_T12.js",["dynamicFunction","294743747899a4a8600b08ab9b1e0e7004e17946bc514ba59f50113e2959db52"]],
  ["test/built-ins/Function/S15.3.2.1_A1_T13.js",["dynamicFunction","dd994f362f70afa08fa593ed3d67ab4c2c960105fe904cce301d84a7712d9ab9"]],
  ["test/built-ins/Function/S15.3.2.1_A1_T2.js",["dynamicFunction","131cdeb46d75d0caf988995845ed3a44ddcda5a58eca579f2544c13aceea5781"]],
  ["test/built-ins/Function/S15.3.2.1_A1_T3.js",["dynamicFunction","279996e2be7441733d9a072f15e251871d602fd71f27408953097d38e03668da"]],
  ["test/built-ins/Function/S15.3.2.1_A1_T4.js",["dynamicFunction","da969a9898f54b39e5851d615306056d502d9e40a31dd4f32b04d41d01a2001b"]],
  ["test/built-ins/Function/S15.3.2.1_A1_T5.js",["dynamicFunction","56f9534abddc5d42f3f020f9bb2179ae3d83847afc547ff97f7fb419c5941a21"]],
  ["test/built-ins/Function/S15.3.2.1_A1_T6.js",["dynamicFunction","88322748e4b26a0213e2a3435b54d0639a6472ed4e7a080d45f6840cd60ae191"]],
  ["test/built-ins/Function/S15.3.2.1_A1_T7.js",["dynamicFunction","e419c4e87a1c6bc73c4935b4c4db4a181b47850360410c7d7052ce9e2e19634c"]],
  ["test/built-ins/Function/S15.3.2.1_A1_T8.js",["dynamicFunction","828c274e293a86ce39de2675c2f3dbc1603a2e15b23075d94f2e1b3b6bf7d7e0"]],
  ["test/built-ins/Function/S15.3.2.1_A1_T9.js",["dynamicFunction","a2ff596d95d1068695cafa1f052a454525c944f3896eaf5b7dcc87b2381c6ec3"]],
  ["test/built-ins/Function/S15.3.2.1_A2_T1.js",["dynamicFunction","235804d210aa57bcd51df4deb9bdc8495fe12fafcc663ed6f305c2c47544eedd"]],
  ["test/built-ins/Function/S15.3.2.1_A2_T2.js",["dynamicFunction","565ee5867dfae567d67105278708ed674606d6c88db70bbb94b2e54926c59842"]],
  ["test/built-ins/Function/S15.3.2.1_A2_T3.js",["dynamicFunction","c9de62fda4ee34ce0810f379fb8185d5df4df7d3c1551e88876c5b5dccce770f"]],
  ["test/built-ins/Function/S15.3.2.1_A2_T4.js",["dynamicFunction","7d918aea3e1abe6035745e59a9f07211a11dfa97530084c24c68c7f019c017fd"]],
  ["test/built-ins/Function/S15.3.2.1_A2_T5.js",["dynamicFunction","bf4aa6e9a541feac830d71a000ceab374b838551e49c09bc92b7fed6a36b3ad6"]],
  ["test/built-ins/Function/S15.3.2.1_A2_T6.js",["dynamicFunction","c40f7e8b897d378bd60b35ded52bb10111830b19778b15ef80b3a3d542856e11"]],
  ["test/built-ins/Function/S15.3.2.1_A3_T1.js",["dynamicFunction","ff82eeef8bf7ec8b3c0e6e690bb098e816e1feb0b5856949e85cefb5b8e86829"]],
  ["test/built-ins/Function/S15.3.2.1_A3_T10.js",["dynamicFunction","25c02fb8333813c800e7baa8a2652c69eef89c0c0cc5638a8e5826b45844d9f0"]],
  ["test/built-ins/Function/S15.3.2.1_A3_T11.js",["dynamicFunction","c9d3cfd3f1c4278055846e56150b1109d6437f024c148561b7eb7a5fe968bc87"]],
  ["test/built-ins/Function/S15.3.2.1_A3_T12.js",["dynamicFunction","af253ffa7a2f79d0cba80412bab5200829c56ce793dae358fb35846710b6625e"]],
  ["test/built-ins/Function/S15.3.2.1_A3_T13.js",["dynamicFunction","89ff4316fdd115925bae4c827258dd55bd93bc4e0889640071ff6f839236adcb"]],
  ["test/built-ins/Function/S15.3.2.1_A3_T14.js",["dynamicFunction","be70fc577253e8d8c78dd528960624d1c8992623b5d3980432e50c3409cedf32"]],
  ["test/built-ins/Function/S15.3.2.1_A3_T15.js",["dynamicFunction","cb5c592f124137f04ff7e15e28d2604d823b8b2266c85330d5ab26910238d675"]],
  ["test/built-ins/Function/S15.3.2.1_A3_T2.js",["dynamicFunction","782a17f0e0434e095231b08931ef702b96b0fc0bfaf19ba429a2234003a2f74c"]],
  ["test/built-ins/Function/S15.3.2.1_A3_T3.js",["dynamicFunction","beda9e8b7b13030f38ad141d9ad8ec1efade4e01ef1b92a95acf88d3d3b1d26e"]],
  ["test/built-ins/Function/S15.3.2.1_A3_T4.js",["dynamicFunction","ae62ee8bb3ce631665beae828527b091530682fca11622e8b1d19830b924e1a3"]],
  ["test/built-ins/Function/S15.3.2.1_A3_T5.js",["dynamicFunction","2bd4f222fe88cf0a4f6cde87c7bc3ff450c4239ab1a647282195003fb182cefd"]],
  ["test/built-ins/Function/S15.3.2.1_A3_T6.js",["dynamicFunction","1255aeba510eadebe5bd2090b54f99f8fe06b039b74abff0319673b8ce63fbcd"]],
  ["test/built-ins/Function/S15.3.2.1_A3_T7.js",["dynamicFunction","13bef7cac00010da6c634185303a440975c6a9bf325fb1d8cd4b90f86cb6bf95"]],
  ["test/built-ins/Function/S15.3.2.1_A3_T8.js",["dynamicFunction","eb011c62eccf88e50c31d5b4e781f2a42adc159a8f15114049d5f709eaf99463"]],
  ["test/built-ins/Function/S15.3.2.1_A3_T9.js",["dynamicFunction","4f2dbb2d79d1a6b8a9f0eefaf45f9b1738bf933575c0c5a5b2e910c3a893c36b"]],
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
  ["test/built-ins/Function/S15.3.2_A1.js",["dynamicMetadata","1a20252056ab436556929e9f33979ae5da9f4bb66e39cb6b9b397a05bf401ab5"]],
  ["test/built-ins/Function/S15.3.5_A1_T1.js",["dynamicMetadata","88dc5c472a2da37f42ddaba7e61136a2fc75a89cae458989688f3dae8b366846"]],
  ["test/built-ins/Function/S15.3.5_A1_T2.js",["dynamicMetadata","c37f56f8dabff4b25aeec629f1afe76917c2dda522d695abc78e545754a0d862"]],
  ["test/built-ins/Function/prototype/call/S15.3.4.4_A2_T2.js",["dynamicMetadata","ccf4e7f728bdfebd441aee0e67543133a463af0c2f28ca26a1fbc5ba1b185614"]],
  ["test/built-ins/Function/instance-name.js",["dynamicMetadataHelper","c1dab727bcc6c8c62e176cc7ab9afcadb0a23b2109dcbeecb5906a59e9f9df07"]],
  ["test/built-ins/Function/S15.3_A3_T1.js",["dynamicLookup","296c979e5665dba8c8a8b31f39ac379e4c01d7792881737b175f13b0342dc1a9"]],
  ["test/built-ins/Function/S15.3_A3_T2.js",["dynamicLookup","6fc44e199cddcf36ec777292ef7af1baaf04654034d59f36b64f8f4395af72df"]],
  ["test/built-ins/Function/S15.3_A3_T3.js",["dynamicLookup","5a109f2bafd54e73725e5c36ab78955e93ecddf64fcc480f23394fed89cbd39a"]],
  ["test/built-ins/Function/S15.3_A3_T4.js",["dynamicLookup","da24cf59d6ca4e437a40b779ce6bed12f6c87978d79c16abfde25598e8b80290"]],
  ["test/built-ins/Function/S15.3_A3_T5.js",["dynamicLookup","48cae28618de54d1fa0361c1d279159c1d4b3c4207d37a27d32f00403ebfd62a"]],
  ["test/built-ins/Function/S15.3_A3_T6.js",["dynamicLookup","1e77057c5b1ea5fd98172ccf07fcfd2a1c8b196f6eeacf111ec41fbdb3b17093"]],
  ["test/built-ins/Function/S15.3.5_A2_T1.js",["dynamicConstruction","bbde674ccb03a49667ff60792ffaf377f53c4c37d8c39057b9fa2ce64a20bb3a"]],
  ["test/built-ins/Function/S15.3.5_A2_T2.js",["dynamicConstruction","bd7cce182b27ffa4d065b6d054b5154653c571ec4f961c800b5d084461e2a255"]],
  ["test/built-ins/Function/S15.3.5_A3_T1.js",["dynamicConstruction","83ea06e2e0e9afa8e2d37ec35b9fbd512c2d339a0d8ed6cc962ab8c93868cbce"]],
  ["test/built-ins/Function/S15.3.5_A3_T2.js",["dynamicConstruction","16418cef71a4f948dbf42310f85e7359df139eb880ed659f86cd245144be96a5"]],
  ["test/built-ins/Object/entries/tamper-with-global-object.js",["enumerationIntrinsicDynamic","4f0a9bd02c8733a08a30d313aff90d98a20c78a52c19976b22b0b86892ffdd31"]],
  ["test/built-ins/Object/values/tamper-with-global-object.js",["enumerationIntrinsicDynamic","f6ba4fe0aa65d7e7eccd05aa36bbe029e85dc6331387d9dbcf1da425dd146d03"]],
  ["test/built-ins/String/prototype/replace/S15.5.4.11_A1_T5.js",["stringReplaceConstruct","798477ee8ee0dbcb281feb018260e6c8f94eb8f196274cb9e30037f2c44b541d"]],
  ["test/built-ins/String/prototype/replace/S15.5.4.11_A1_T6.js",["stringReplaceConstruct","da753c2f4b7fc41b1cda322cfea889ae3f8d0d6301e485d853337282a7b3adf1"]],
  ["test/built-ins/String/prototype/slice/S15.5.4.13_A1_T5.js",["stringFunctionSpan","88c5cd7873892684e25279cdd836e80df26d8239c2bcdafb0bd6f46b97463460"]],
  ["test/built-ins/String/prototype/substring/S15.5.4.15_A1_T5.js",["stringFunctionSpan","767ea009dd9b382eecc480a2b557a4768054c87e777beb0e6c77614757e27d9f"]],
  ["test/built-ins/String/prototype/match/S15.5.4.10_A1_T3.js",["stringBoundMatch","e9d6fc2985ff3da6cc1d6305b75c3948646652ee02c8054fd8fd2a2eb3f9d6eb"]],
  ["test/built-ins/String/prototype/split/checking-by-using-eval.js",["stringBoundSplit","dcc5c2fa6cc8c382fa298298528ee4ca62cc0940f882bf429165177e6bb7489d"]],
]);

const allowed = new Set(Array.from(scripts.values(), ([profile]) => profile));
export const compileProfile = profile => allowed.has(profile);

const goalHarness = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["isConstructor.js","68e1a3e4565a8d33ea7fc918627fbbf446bcf14d7a939777616b2b545a5e7d32"],
  ["wellKnownIntrinsicObjects.js","bf52f7cca33e62937a9f800b67f6c9d4e4a0bc5819115223f6782f8cb84536a4"],
]);

function verifyGoalHarness(row,profile,harness) {
  const names = [...goalHarness.keys()].slice(0,profile === "generatorGoalIntrinsic" ? 4 : 2);
  assert.deepEqual(row.harness,profile==="regExpBraced"?[...names,"compareArray.js"]:names,row.path);
  for (const name of names) assert.equal(sha256(harness.get(name)),goalHarness.get(name),name);
}

function boundGlobal(profile) {
  return profile === "stringBoundMatch" || profile === "stringBoundSplit";
}

const beforeBound = new Script(`
  Object.isExtensible(globalThis) &&
  !Object.hasOwn(globalThis, "toString") &&
  globalThis.toString === Object.prototype.toString &&
  Object.getOwnPropertyDescriptor(Object.prototype, "toString").writable &&
  !(Symbol.toStringTag in globalThis) &&
  Object.prototype.toString.call(globalThis) === "[object Object]"
`);
const afterBound = new Script(`
  Object.hasOwn(globalThis, "toString") &&
  globalThis.toString === Object.prototype.toString
`);

const splitParent = new Script(`
  Object.getPrototypeOf(Object.getPrototypeOf(globalThis)) === Object.prototype &&
  !Object.hasOwn(Object.getPrototypeOf(globalThis), "toString")
`);
const splitResult = new Script(`
  globalThis.toString === Object.prototype.toString &&
  __class__ === "[object Undefined]" && Array.isArray(__split) &&
  __split.length === 2 && __split[0] === "" && __split[1] === "object Object]"
`);

// Probe only the bare store in another ordinary realm. Script source and
// its catch block remain unchanged in the primary observation.
function checkContextualStore(mode,path) {
  const fresh = scriptContext({codeGeneration:{strings:false,wasm:false}});
  const strict = mode === "strict";
  const probe = new Script((strict ? '"use strict";' : '') + `
    var caught;
    try { toString = Object.prototype.toString; }
    catch (e) { caught = e; }
    [Object.hasOwn(globalThis,"toString"), caught === undefined,
     caught === undefined ? null : Object.getPrototypeOf(caught) === ReferenceError.prototype,
     globalThis.toString === Object.prototype.toString]
  `);
  assert.equal(beforeBound.runInContext(fresh,{timeout:1000}),true,path);
  assert.equal(splitParent.runInContext(fresh,{timeout:1000}),true,path);
  assert.deepEqual(Array.from(probe.runInContext(fresh,{timeout:1000})),
    strict ? [false,false,true,true] : [true,true,null,true],path);
}

export function monitorBoundGlobal(ctx,profile,path,mode) {
  if (!boundGlobal(profile)) return;
  assert.equal(beforeBound.runInContext(ctx,{timeout:1000}),true,path);
  if (profile === "stringBoundMatch")
    return () => assert.equal(afterBound.runInContext(ctx,{timeout:1000}),true,path);
  assert.equal(splitParent.runInContext(ctx,{timeout:1000}),true,path);
  checkContextualStore(mode,path);
  return () => {
    assert.equal(splitResult.runInContext(ctx,{timeout:1000}),true,path);
    assert.equal(afterBound.runInContext(ctx,{timeout:1000}),mode !== "strict",path);
  };
}

export function constructorScript(row,profile,source,harness) {
  if (!compileProfile(profile)) return false;
  const { path } = row;
  assert.deepEqual(scripts.get(path),[profile,row.sha256],path);
  assert.equal(sha256(source),row.sha256,path);
  if (bracedProfile(profile)) {
    bracedInputs(row,profile,source,harness);
    verifyGoalHarness(row,profile,harness);
  }
  if (profile === "stringSplitEval") {
    splitEvalInputs(row,profile,source);
    verifyGoalHarness(row,profile,harness);
  }
  if (profile === "annexDynamicComment") assert.deepEqual(row.includes,[],path);
  if (profile === "regExpInstanceStorage" || profile === "annexDynamicComment") {
    assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.modes],
      ["positive",null,[],[],[],["sloppy","strict"]],path);
    verifyGoalHarness(row,profile,harness);
  }
  if (boundGlobal(profile) || ["stringFunctionSpan","stringReplaceConstruct","generatorGoal","generatorGoalIntrinsic"].includes(profile))
    verifyGoalHarness(row,profile,harness);
  return true;
}
