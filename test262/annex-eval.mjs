import { createHash } from "node:crypto";
import assert from "node:assert/strict";
import { makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/annexB/language/eval-code/direct/func-block-decl-eval-func-existing-block-fn-no-init.js",{"sha256":"a60b3a45082539e3e89297353f9c7e525821adf095a2ca06d635771878e7cfb6","kind":"existing-block-fn-no-init","probes":1,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-block-decl-eval-func-existing-block-fn-update.js",{"sha256":"661dea977bdb9d3cdb43e050e34f0f4a90afd6076b88da644e89a4f4b4a78ec9","kind":"existing-block-fn-update","probes":2,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-block-decl-eval-func-existing-fn-no-init.js",{"sha256":"b80403f42d28f0b0dc5e544ee2526b70ef44753ca8378490caaf2646b3056988","kind":"existing-fn-no-init","probes":1,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-block-decl-eval-func-existing-fn-update.js",{"sha256":"2145d3e01c7e952120bd84bf2083f83162d8610f08e56e0257f983093f91d93b","kind":"existing-fn-update","probes":2,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-block-decl-eval-func-existing-var-no-init.js",{"sha256":"a88aa40f5e11d000a4e5cf21872cb26e34a023c978c55d057d43820e4fd15ac7","kind":"existing-var-no-init","probes":1,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-block-decl-eval-func-existing-var-update.js",{"sha256":"37f032994eb7f8c4b94df50d0e3dbc94992839a7e28d0e922da6be53ce1c1aae","kind":"existing-var-update","probes":2,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-block-decl-eval-func-update.js",{"sha256":"64a85a7d2dc9d73747eab038b83d5f4dcb6ae5158fc5a833bd1436b38017eff2","kind":"update","probes":2,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-decl-a-eval-func-existing-block-fn-no-init.js",{"sha256":"be808c7702f1f9567f2787481d601fa62c61e2b560ec1ba363b78102563a20d1","kind":"existing-block-fn-no-init","probes":1,"caller":true,"alternate":true}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-decl-a-eval-func-existing-block-fn-update.js",{"sha256":"eb18c8f8e2c5873dd3bcc4a85bdd17193cfc23c7fec87769919061e6dce445fd","kind":"existing-block-fn-update","probes":2,"caller":true,"alternate":true}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-decl-a-eval-func-existing-fn-no-init.js",{"sha256":"b798724c8160699dcc2d9a704676f70331d9f9d069b7edb944f086fd5a3780a6","kind":"existing-fn-no-init","probes":1,"caller":true,"alternate":true}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-decl-a-eval-func-existing-fn-update.js",{"sha256":"298cfef6842d78f844f5c4fbbcdfa0df605ad9e0da34d3287207baff981930ce","kind":"existing-fn-update","probes":2,"caller":true,"alternate":true}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-decl-a-eval-func-existing-var-no-init.js",{"sha256":"dbdf9a11f9708c5744eb28c1f6ac204d158b3e2c31c857bdd4f93eefb98b4ce3","kind":"existing-var-no-init","probes":1,"caller":true,"alternate":true}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-decl-a-eval-func-existing-var-update.js",{"sha256":"f940b0db5de9d54782f1a521617417592dd73197ed8b62b4c958a32ee3d42a00","kind":"existing-var-update","probes":2,"caller":true,"alternate":true}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-decl-a-eval-func-update.js",{"sha256":"2b8bc0a819526695e985de68f738bb2f3d3a26f80167a8132cc1a889398f5af3","kind":"update","probes":2,"caller":true,"alternate":true}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-decl-b-eval-func-existing-block-fn-no-init.js",{"sha256":"d49da6b05baf0b4e2a85b20a8da5f9231f7a2d60e63b62ae6efecc4df73c0cf9","kind":"existing-block-fn-no-init","probes":1,"caller":true,"alternate":true}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-decl-b-eval-func-existing-block-fn-update.js",{"sha256":"c1b562d9998733ad1ede66d136b632fb6a235d358faaf1589eee098c28c295c8","kind":"existing-block-fn-update","probes":2,"caller":true,"alternate":true}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-decl-b-eval-func-existing-fn-no-init.js",{"sha256":"01a1845e420260849d5c3b973770969cc3750da90f6c6f3efb04391057b3c9c5","kind":"existing-fn-no-init","probes":1,"caller":true,"alternate":true}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-decl-b-eval-func-existing-fn-update.js",{"sha256":"48100859888bba6a5e822a7e3dd5def7ae1e3a992b07175d6d17c39346b3223c","kind":"existing-fn-update","probes":2,"caller":true,"alternate":true}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-decl-b-eval-func-existing-var-no-init.js",{"sha256":"2f8846f168d5e92b4ebc097448b89ee1b69e292fce4651504e7c7691ea129108","kind":"existing-var-no-init","probes":1,"caller":true,"alternate":true}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-decl-b-eval-func-existing-var-update.js",{"sha256":"3d7229f3f1f2c8d2c3df56cd19f533f8295aa4fdc50ebb736e5505e56c6ed692","kind":"existing-var-update","probes":2,"caller":true,"alternate":true}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-decl-b-eval-func-update.js",{"sha256":"3395d1899fec6d9bb2f95b12e7a99ecd3ee0d28c9214d7a8a96a38eb7c8e709d","kind":"update","probes":2,"caller":true,"alternate":true}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-stmt-eval-func-existing-block-fn-no-init.js",{"sha256":"f58366d3657370d489869af46dcf172b00faac14584b0e9eae2d81d4d9457595","kind":"existing-block-fn-no-init","probes":1,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-stmt-eval-func-existing-block-fn-update.js",{"sha256":"84671d699c38bd1a67dddff17c17eab70347ab6921a4ec25167e55f2a741ba1d","kind":"existing-block-fn-update","probes":2,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-stmt-eval-func-existing-fn-no-init.js",{"sha256":"e558ab2d9efdab023a0155153e681214bfa2af38695938e426569fa7fb00214e","kind":"existing-fn-no-init","probes":1,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-stmt-eval-func-existing-fn-update.js",{"sha256":"658ed0acc8265f0ac32a5647e490aacb2596adecf7ee5521b33e5c2a9620a158","kind":"existing-fn-update","probes":2,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-stmt-eval-func-existing-var-no-init.js",{"sha256":"b4dbc3ce6e58ac6b060b21699beb52e18e73e67b1b9498e4efb06abc9395770e","kind":"existing-var-no-init","probes":1,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-stmt-eval-func-existing-var-update.js",{"sha256":"73164768b4912f2ce1e296ef9ea4ece524434c23ccf833ccfd51fddcc9fa000a","kind":"existing-var-update","probes":2,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-stmt-eval-func-update.js",{"sha256":"ea2c509271c9aa49ef327e6004155521532a3ae40f27ddb140bc4c2aa3e7d83c","kind":"update","probes":2,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-no-else-eval-func-existing-block-fn-no-init.js",{"sha256":"93fc68fd8c7c968b7e3c309382d22b1d3e0c5ca207a0348e7762ba9d8fb06cd3","kind":"existing-block-fn-no-init","probes":1,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-no-else-eval-func-existing-block-fn-update.js",{"sha256":"cc6e71c52d65746bff151d5dc6f40e9ad285a4e3696b100ebdac1dd2f96beed7","kind":"existing-block-fn-update","probes":2,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-no-else-eval-func-existing-fn-no-init.js",{"sha256":"44f32eb88eb276e500f5889372a812764a890254075ebb550aff610e30627c57","kind":"existing-fn-no-init","probes":1,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-no-else-eval-func-existing-fn-update.js",{"sha256":"50142ce88a0209c89bb0f4a0bdb8e88babd0912f96b278b09e8bc6e2cf72d681","kind":"existing-fn-update","probes":2,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-no-else-eval-func-existing-var-no-init.js",{"sha256":"fb93e66eb6f06f11de53bdc5d63535583be9c0463be786022d54e17f2059771f","kind":"existing-var-no-init","probes":1,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-no-else-eval-func-existing-var-update.js",{"sha256":"4cf5bcd9abb19f70dd35d6c78e4a3b90b6fddb4c5ecf917aea175253c50c8d5b","kind":"existing-var-update","probes":2,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-no-else-eval-func-update.js",{"sha256":"066ed1a928fd6776499e03a66655bd2c9a2f3dfa73f3784bb50f0abbf8ba374f","kind":"update","probes":2,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-stmt-else-decl-eval-func-existing-block-fn-no-init.js",{"sha256":"638f3030a70fbfe2f289b53c787581973d68cd7c64b6b6de55dbe5e97f5183a9","kind":"existing-block-fn-no-init","probes":1,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-stmt-else-decl-eval-func-existing-block-fn-update.js",{"sha256":"a3249a1355e27e64221ac82e8c92ef965fcf335dd62b558fe63e45c08479cdf2","kind":"existing-block-fn-update","probes":2,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-stmt-else-decl-eval-func-existing-fn-no-init.js",{"sha256":"9484c3ee099fa20330090dc3fa41e8dce990af9c6244f9d193c5b46be16c5092","kind":"existing-fn-no-init","probes":1,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-stmt-else-decl-eval-func-existing-fn-update.js",{"sha256":"416b54108d48a14d84e66c7f1f60ad742c12169f6f6ac896273c5bb8f4656f09","kind":"existing-fn-update","probes":2,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-stmt-else-decl-eval-func-existing-var-no-init.js",{"sha256":"1dc0c607e2838a8e067d6098ea1edb3f1b1a4071e639b33de6ac817ca81a590e","kind":"existing-var-no-init","probes":1,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-stmt-else-decl-eval-func-existing-var-update.js",{"sha256":"79ddbda84f071e9c2e6d586f81c38f442e620c2c1b1176c4b2a731d79b7c99d9","kind":"existing-var-update","probes":2,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-stmt-else-decl-eval-func-update.js",{"sha256":"aa36ecb04de6c4b2f1b0046958c1f851ad63563c8bb3247d68fed90a01f390bb","kind":"update","probes":2,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-switch-case-eval-func-existing-block-fn-no-init.js",{"sha256":"fea6f5c200a1713621baa32930ae59fd6fb824c763ce3a109ebd6324974d6592","kind":"existing-block-fn-no-init","probes":1,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-switch-case-eval-func-existing-block-fn-update.js",{"sha256":"14c77c8978f343d6b5fcbb399ba2ff6f62f1631dcece308751aab0a97c333c55","kind":"existing-block-fn-update","probes":2,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-switch-case-eval-func-existing-fn-no-init.js",{"sha256":"6f670e73e0d21ccec96baa73935b82be2701b967a1da80859ddcb67b76f3832f","kind":"existing-fn-no-init","probes":1,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-switch-case-eval-func-existing-fn-update.js",{"sha256":"6f2e0e865c2ed076a7d54feaa8d99f7e6d3ca152a4b0e410e5e577d65f08eaf6","kind":"existing-fn-update","probes":2,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-switch-case-eval-func-existing-var-no-init.js",{"sha256":"896ee8578f7f511b9dcc29c9c67f30dfdccb3ba7e91b63e619bbd406878707e1","kind":"existing-var-no-init","probes":1,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-switch-case-eval-func-existing-var-update.js",{"sha256":"8af7ff6b6a3597213b5b2b3c6c64b02097f5c146298a71e4d136241df9889b83","kind":"existing-var-update","probes":2,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-switch-case-eval-func-update.js",{"sha256":"a4bf371067e8254e37bfa5489dd4fb4674f0578167c4e9fa5e60e64b63dd39b8","kind":"update","probes":2,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-switch-dflt-eval-func-existing-block-fn-no-init.js",{"sha256":"308302ac033e82b96a05634e01f8a5edb742f7d3dd4ce444140b996ffdd30005","kind":"existing-block-fn-no-init","probes":1,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-switch-dflt-eval-func-existing-block-fn-update.js",{"sha256":"9b81363e3de85c09b7be6e25eb2e19df166b52c6cb79d52a369206a0ec0a07c1","kind":"existing-block-fn-update","probes":2,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-switch-dflt-eval-func-existing-fn-no-init.js",{"sha256":"78add4cc2bea80e7eb49dc07249de6b5584e6e258fba79ec4916bebb14356c8f","kind":"existing-fn-no-init","probes":1,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-switch-dflt-eval-func-existing-fn-update.js",{"sha256":"f295612d95379d3f39c8e8f49b05a440ef1105a5898cb6258fbb9dfcaacd76bb","kind":"existing-fn-update","probes":2,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-switch-dflt-eval-func-existing-var-no-init.js",{"sha256":"6ec2faab92e2eba57bdb9dc4c8216bf3ca08322737b554dc433c92451bfacb80","kind":"existing-var-no-init","probes":1,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-switch-dflt-eval-func-existing-var-update.js",{"sha256":"21ba5559cf10cd3dbd83436e1f340cea6f125f72a7c34c99e408391cfd326e72","kind":"existing-var-update","probes":2,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-switch-dflt-eval-func-update.js",{"sha256":"4fa38b02970440654641a124cb3404752d8c47a3d6dc28e675e5a672b0a91160","kind":"update","probes":2,"caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-block-decl-eval-global-existing-block-fn-no-init.js",{"sha256":"ee80b3b3829423cd461906f91e97045da3a105de39b8c2396a6dd15272cbea25","kind":"existing-block-fn-no-init","probes":1,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-block-decl-eval-global-existing-block-fn-update.js",{"sha256":"5da67cc7e3bc930063279df624dd4d7322b2cc2dfb1e960a0c1d63a840c030df","kind":"existing-block-fn-update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-block-decl-eval-global-existing-fn-no-init.js",{"sha256":"5183c3e35a5706573c70da6c1e45d8a26f54353ddabf69e637d62506c4115ebc","kind":"existing-fn-no-init","probes":1,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-block-decl-eval-global-existing-fn-update.js",{"sha256":"3e23b31648d210445466f0a67604be49e90534990598468fd8dee74fed49ea2d","kind":"existing-fn-update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-block-decl-eval-global-existing-var-no-init.js",{"sha256":"ec74da717adf8805938dbd66ae804e3f94c31c164c0ff530a4457728e4b52d19","kind":"existing-var-no-init","probes":1,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-block-decl-eval-global-existing-var-update.js",{"sha256":"c4c86253ac715bbc9ffb98006cecf91b1aff61a7b4bfe2f90dc05fb77e367133","kind":"existing-var-update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-block-decl-eval-global-update.js",{"sha256":"f40827bd6fb19472e51a015f6e35b04f2d99f8182c5d392a3d51f3c5ccbdf5d2","kind":"update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-decl-a-eval-global-existing-block-fn-no-init.js",{"sha256":"d994a1a9e93a2b3b5a70ae72ed5c911c8e61348092b4b2c1856cbec1024ac9e7","kind":"existing-block-fn-no-init","probes":1,"caller":false,"alternate":true}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-decl-a-eval-global-existing-block-fn-update.js",{"sha256":"0cc22e1f578ad21e4ce847060136f4b4f52f24c771fd7ea2a7c682125f1f54b3","kind":"existing-block-fn-update","probes":2,"caller":false,"alternate":true}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-decl-a-eval-global-existing-fn-no-init.js",{"sha256":"bc2e6831b1e5236bc143dcd865ff3a90a648d68dbc7aed016312288a9c32e513","kind":"existing-fn-no-init","probes":1,"caller":false,"alternate":true}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-decl-a-eval-global-existing-fn-update.js",{"sha256":"a5027c100d6d95926d8fd18342ec1551a869ac1dde044a7abe63befc5082f417","kind":"existing-fn-update","probes":2,"caller":false,"alternate":true}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-decl-a-eval-global-existing-var-no-init.js",{"sha256":"1ba4dbe11b66035e10a77236ee1bedbe9e81a08de29d3dccb2c172fc19294764","kind":"existing-var-no-init","probes":1,"caller":false,"alternate":true}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-decl-a-eval-global-existing-var-update.js",{"sha256":"5d8937cd12c43388dd9c6a0d7b939724e4dddd4318533d72ce4457e30a1a39ed","kind":"existing-var-update","probes":2,"caller":false,"alternate":true}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-decl-a-eval-global-update.js",{"sha256":"d3eee4f537fe43f0bb5217472d4647e814cbd40eed96fb10756a869d5c00a71d","kind":"update","probes":2,"caller":false,"alternate":true}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-decl-b-eval-global-existing-block-fn-no-init.js",{"sha256":"c2af4919d205351311dc8d38ae923f0003df13911b192bf1c7e752c884be7bcf","kind":"existing-block-fn-no-init","probes":1,"caller":false,"alternate":true}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-decl-b-eval-global-existing-block-fn-update.js",{"sha256":"7921c3d75fbb2b4c668813a1bd86b8d7e601dc1c0008c392a76601647c267d3a","kind":"existing-block-fn-update","probes":2,"caller":false,"alternate":true}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-decl-b-eval-global-existing-fn-no-init.js",{"sha256":"f6910a964e71a19016d1fddd10fd4cd1306ad1b098d9bc39c6f7bf8e772f5228","kind":"existing-fn-no-init","probes":1,"caller":false,"alternate":true}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-decl-b-eval-global-existing-fn-update.js",{"sha256":"5b9a871be8493cc056342cc48e4a9fd7dbf39aa533b6dbaf5b6e14412fd36e90","kind":"existing-fn-update","probes":2,"caller":false,"alternate":true}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-decl-b-eval-global-existing-var-no-init.js",{"sha256":"bc0cf6374132e3e9fea5da5f3eaeb11c752b51bbdca7476ea6ca1af2dcca1e22","kind":"existing-var-no-init","probes":1,"caller":false,"alternate":true}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-decl-b-eval-global-existing-var-update.js",{"sha256":"63f018d435299fd401a26535ccc141e41a2b890757dd826064ebd99a50a35a37","kind":"existing-var-update","probes":2,"caller":false,"alternate":true}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-decl-b-eval-global-update.js",{"sha256":"e0a1feed3a729334d7bfd71a1f13c6f689cc276c6d329f8167cf60a5a30a3700","kind":"update","probes":2,"caller":false,"alternate":true}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-stmt-eval-global-existing-block-fn-no-init.js",{"sha256":"ad19a01f3f5aba4708a020f1a9c3574674cb15bb5ddc5acfc2ef7a2482abf424","kind":"existing-block-fn-no-init","probes":1,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-stmt-eval-global-existing-block-fn-update.js",{"sha256":"34ff0502e438392caaab2841653d862c4be6bb822d711fefa27a65ea40d23a4f","kind":"existing-block-fn-update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-stmt-eval-global-existing-fn-no-init.js",{"sha256":"86e61641301fe61055fbcfe8b314df4449bef74531bacfc2e0e5163c71a4014a","kind":"existing-fn-no-init","probes":1,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-stmt-eval-global-existing-fn-update.js",{"sha256":"caad870a4baed7f96426f4c20f53b0941c19d4a6e6218fd34f1794683731b49d","kind":"existing-fn-update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-stmt-eval-global-existing-var-no-init.js",{"sha256":"da02cf9220081eb799195226de61fcb083dde3ef8215cd3bec5904b351ad33e8","kind":"existing-var-no-init","probes":1,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-stmt-eval-global-existing-var-update.js",{"sha256":"420cb5234d113d30d3fe359c55788cfadc611670924beaf44049dfe16200ee9d","kind":"existing-var-update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-stmt-eval-global-update.js",{"sha256":"340c7a7d856a1054eb6435a3de94ca69d8bb1a785f22e0dbacb3595152701b87","kind":"update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-decl-no-else-eval-global-existing-block-fn-no-init.js",{"sha256":"d77ac1263d2845f91c125cc45dee8dbadcf661d21a24a0baf37c39cc67e02fff","kind":"existing-block-fn-no-init","probes":1,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-decl-no-else-eval-global-existing-block-fn-update.js",{"sha256":"f4530fd72dcc7763cd5da937b525ba88c8bb3441667e37d9a8965ca13a606bc8","kind":"existing-block-fn-update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-decl-no-else-eval-global-existing-fn-no-init.js",{"sha256":"1d5afccea3e4d283d52b552a4bb8e7a18720909c9c6027aa792f1edc7b984d11","kind":"existing-fn-no-init","probes":1,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-decl-no-else-eval-global-existing-fn-update.js",{"sha256":"8eacb3797cb1c109a62e0d544538e0f4a61f770033b8b7ae4f9bf7bd4556ceb9","kind":"existing-fn-update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-decl-no-else-eval-global-existing-var-no-init.js",{"sha256":"8edc588acc5bb066694d104a419c22d225ed6fdbd27f244f30e9a2ec48537bdc","kind":"existing-var-no-init","probes":1,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-decl-no-else-eval-global-existing-var-update.js",{"sha256":"297e866c51db801811d8792c44d4209267de1e04da8bee87376dc34aa401a22c","kind":"existing-var-update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-decl-no-else-eval-global-update.js",{"sha256":"d29e43aabc24c089f4fa72063fabc13e1fe25304725baf73bd79c55d169ed70f","kind":"update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-stmt-else-decl-eval-global-existing-block-fn-no-init.js",{"sha256":"5c272da4cd76330f9891e5226739779fbb663000b308ccc3f49a40b27b235ab7","kind":"existing-block-fn-no-init","probes":1,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-stmt-else-decl-eval-global-existing-block-fn-update.js",{"sha256":"0db0849bdd16354c78faa18fbd49b869c051d9e8b3b97e4a1c17ec55318c3b65","kind":"existing-block-fn-update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-stmt-else-decl-eval-global-existing-fn-no-init.js",{"sha256":"aa31e93a9d8a46526406b3fe84ecdea4614a52543c4335187f2a69bbafa8a563","kind":"existing-fn-no-init","probes":1,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-stmt-else-decl-eval-global-existing-fn-update.js",{"sha256":"8b44c61ad5b36e68becd60426c8c532da42063197fcdf66b8823e9125742864e","kind":"existing-fn-update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-stmt-else-decl-eval-global-existing-var-no-init.js",{"sha256":"5f4e536c06e18fbfbc33998eec9acef5cfdcbb371aa4b628aa41a7564f4ab707","kind":"existing-var-no-init","probes":1,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-stmt-else-decl-eval-global-existing-var-update.js",{"sha256":"6959ecd834a1a47809dec4814806e595687c0899cfcf88ac624b0e66cc1c5c70","kind":"existing-var-update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-stmt-else-decl-eval-global-update.js",{"sha256":"1f05307f516520030cd7a0a613326a4a5c6cf70b33a3a7109a8c2c75523cf07d","kind":"update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-switch-case-eval-global-existing-block-fn-no-init.js",{"sha256":"ea14d26cbce2742d1b4fbe707c62c6721b54f1681980ece31a57769fd40135d6","kind":"existing-block-fn-no-init","probes":1,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-switch-case-eval-global-existing-block-fn-update.js",{"sha256":"4f558b62fcdcd32757a6df3a5b2f2ea1350c5c64b2c4377460191b17cb6ce421","kind":"existing-block-fn-update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-switch-case-eval-global-existing-fn-no-init.js",{"sha256":"547064ada2986edc9fb11ec989bd4b553709dec19c0393fa47e374812cd65eb7","kind":"existing-fn-no-init","probes":1,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-switch-case-eval-global-existing-fn-update.js",{"sha256":"73805e626fabcdb0da177075f095f0d4e2fcfc94023c670d7e14ff96d7b88c77","kind":"existing-fn-update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-switch-case-eval-global-existing-var-no-init.js",{"sha256":"c32b983b097136f12b36c3acd6fb56afcd05c47bf847b9b9354d82620a15a007","kind":"existing-var-no-init","probes":1,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-switch-case-eval-global-existing-var-update.js",{"sha256":"30ef2c2e049065e2f51a299c696624cccff8b2c788392f0b0019461dc1958b40","kind":"existing-var-update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-switch-case-eval-global-update.js",{"sha256":"346deaa75cf8eb6ff26bd1b762e07109a313e36cdabbf106be690644917cea89","kind":"update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-switch-dflt-eval-global-existing-block-fn-no-init.js",{"sha256":"e2ff4e697f6d1d342b50af386e563f10482ef7a60b206cee0a15f1846fa00560","kind":"existing-block-fn-no-init","probes":1,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-switch-dflt-eval-global-existing-block-fn-update.js",{"sha256":"4237774d29524279a8634f059cc4a50b0a20df79ce410ecd196188cdc67ceee7","kind":"existing-block-fn-update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-switch-dflt-eval-global-existing-fn-no-init.js",{"sha256":"7eb33d38d77f678d2c1f61b89a7fdf1b114f39cc303fe2c87f10482778a04590","kind":"existing-fn-no-init","probes":1,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-switch-dflt-eval-global-existing-fn-update.js",{"sha256":"fc44a1f7ce795591131df4943ec7aa8807f7ede683b4bbc9e8db91b8d2b19ce4","kind":"existing-fn-update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-switch-dflt-eval-global-existing-var-no-init.js",{"sha256":"151d5f9bd36331ab6eb3a1bc51f656dd3afbc397e21aa5835208fa25e71dfbad","kind":"existing-var-no-init","probes":1,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-switch-dflt-eval-global-existing-var-update.js",{"sha256":"45769ab6f39e975cd65bc76ddb5aa4fb7bdee736b794b07d3c75acb1afc12de1","kind":"existing-var-update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-switch-dflt-eval-global-update.js",{"sha256":"a7f61aa2133c897af161400e43db3f7b3718c49975670f159d59103cd8bcc556","kind":"update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-block-decl-eval-global-existing-block-fn-no-init.js",{"sha256":"dbaaa71991de66dc063b0138dd17cebe51dcab9e67e476396958855b6df3278c","kind":"existing-block-fn-no-init","probes":1,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-block-decl-eval-global-existing-block-fn-update.js",{"sha256":"98b388217e472bff77cbb9369b912b6c4d2f352763fa63ea01ab6857e51819d9","kind":"existing-block-fn-update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-block-decl-eval-global-existing-fn-no-init.js",{"sha256":"9bcf6a50668b89070a2e11b6e9494216a97eee363b9cd676b412d4abf2b96903","kind":"existing-fn-no-init","probes":1,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-block-decl-eval-global-existing-fn-update.js",{"sha256":"a954757749989f42bdf7a6e156349b1b0e4b22c374bf526bd35b2f05b3c4c82c","kind":"existing-fn-update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-block-decl-eval-global-existing-var-no-init.js",{"sha256":"da9b8c223fdc2383dd59d6f9adc0b266759f0b1b51a8f7c6991b3ec88caab278","kind":"existing-var-no-init","probes":1,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-block-decl-eval-global-existing-var-update.js",{"sha256":"7bd6c4d578f4bdda47d5bc7355bb4e91a792bec34d402208f1ef43a8d251553e","kind":"existing-var-update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-block-decl-eval-global-update.js",{"sha256":"eb6b06f9e9b0deba9320b9ab0d2e34a9cadd9a08c04932dc3fd03be9c11730c9","kind":"update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-decl-a-eval-global-existing-block-fn-no-init.js",{"sha256":"634086b025552b3958934acdc01d595f7e884fc06fcdbd04756b74b9fd300f77","kind":"existing-block-fn-no-init","probes":1,"caller":false,"alternate":true}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-decl-a-eval-global-existing-block-fn-update.js",{"sha256":"834be2ac366feb9b645e4423267bfc9255d158382464ec5248355bb8829979f9","kind":"existing-block-fn-update","probes":2,"caller":false,"alternate":true}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-decl-a-eval-global-existing-fn-no-init.js",{"sha256":"1334f4808e624b8fd510d972ad57f48f8825051dde3711f2649e398ac352d3a5","kind":"existing-fn-no-init","probes":1,"caller":false,"alternate":true}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-decl-a-eval-global-existing-fn-update.js",{"sha256":"eb92c038fe95a22930fc6cd47f982fe6eb93959666cc60d22c2dd6273d9671dd","kind":"existing-fn-update","probes":2,"caller":false,"alternate":true}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-decl-a-eval-global-existing-var-no-init.js",{"sha256":"2c9afb7f79389cd80481a2cd2966f2fca8a7e08dfe134ae9db2461209fb94cfd","kind":"existing-var-no-init","probes":1,"caller":false,"alternate":true}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-decl-a-eval-global-existing-var-update.js",{"sha256":"89d4d58a70496291799f3e4603328d6c1869b6ff306a322586da956435c0b956","kind":"existing-var-update","probes":2,"caller":false,"alternate":true}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-decl-a-eval-global-update.js",{"sha256":"1308fb8cefda5f1500aa26d070b91d421dc8fb8e74e71ed5bd7e0ff4c0ebdc14","kind":"update","probes":2,"caller":false,"alternate":true}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-decl-b-eval-global-existing-block-fn-no-init.js",{"sha256":"06d8b2b16baa4e25a171dd4fd01c9b7499bb3e36fe4a03d59961869a0908a5b1","kind":"existing-block-fn-no-init","probes":1,"caller":false,"alternate":true}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-decl-b-eval-global-existing-block-fn-update.js",{"sha256":"b8e2a847bb833c68074b2efffc82b53eb0dab742ef6d4efe40ac6b1bd0b154c5","kind":"existing-block-fn-update","probes":2,"caller":false,"alternate":true}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-decl-b-eval-global-existing-fn-no-init.js",{"sha256":"1ea61266494cbc2fcdc3b028650cb350b25d4242bb6278fcfb34870a7193213d","kind":"existing-fn-no-init","probes":1,"caller":false,"alternate":true}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-decl-b-eval-global-existing-fn-update.js",{"sha256":"b05fafdfba86a4eff4643f722f8e95f6f2ae5e1a87b0b9cc5c5db1c5dc8ce38f","kind":"existing-fn-update","probes":2,"caller":false,"alternate":true}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-decl-b-eval-global-existing-var-no-init.js",{"sha256":"059ce02b0b9b4f7a7630c2a27683398a975692f3f1c0ccf407253e5e7b320eac","kind":"existing-var-no-init","probes":1,"caller":false,"alternate":true}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-decl-b-eval-global-existing-var-update.js",{"sha256":"d58003b0b83280eb4a513a887f19ab2b46c2b5954bddd927cd69de6199696f87","kind":"existing-var-update","probes":2,"caller":false,"alternate":true}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-decl-b-eval-global-update.js",{"sha256":"1346004db6629ea54615d51ccd9ba7107d6542e25dc2c31d050a10a6075ca3b2","kind":"update","probes":2,"caller":false,"alternate":true}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-stmt-eval-global-existing-block-fn-no-init.js",{"sha256":"b504ba7499139a5ee02b6488eed1fba4fd4ad1c046aadcf9b3f11b49b45fdc15","kind":"existing-block-fn-no-init","probes":1,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-stmt-eval-global-existing-block-fn-update.js",{"sha256":"457968473a4659c891ccfb49ce69b95f716ca7103373240a5ff7bc2d5536c94a","kind":"existing-block-fn-update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-stmt-eval-global-existing-fn-no-init.js",{"sha256":"f0703ccfc2787b2948ab69ccfd37981f2f684c25d9e08a0c7beb77f0b7539961","kind":"existing-fn-no-init","probes":1,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-stmt-eval-global-existing-fn-update.js",{"sha256":"49a0f29c1e7e71c5be4295efd625df1f6542df0daabcab3026cb61afc7c6e8ff","kind":"existing-fn-update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-stmt-eval-global-existing-var-no-init.js",{"sha256":"34f1ffe6cad66ce9271f3466900cc9f7d8fea8f82502dd494dd697830ba3dbe5","kind":"existing-var-no-init","probes":1,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-stmt-eval-global-existing-var-update.js",{"sha256":"6d4f7a6b7d659922ed30e0734de36b6c16d15dcdb1250eebbc37646c909fa830","kind":"existing-var-update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-stmt-eval-global-update.js",{"sha256":"782935f9d96aee1db31e16f8a3c0246e5bc09eecb69a3812450730125cde1bf7","kind":"update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-no-else-eval-global-existing-block-fn-no-init.js",{"sha256":"9e03a94279f516d3aff4fab7dfeb71b776bbf1d0d4e67bc295f5196931280813","kind":"existing-block-fn-no-init","probes":1,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-no-else-eval-global-existing-block-fn-update.js",{"sha256":"03202eb4792d4347502ad73fdc67edf01c3c1d96bb6e426d4cdf7ec09c05bb50","kind":"existing-block-fn-update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-no-else-eval-global-existing-fn-no-init.js",{"sha256":"0c7c34fbe6884f71990615e04955a174846555478a48fc5f695a28162a64e1c0","kind":"existing-fn-no-init","probes":1,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-no-else-eval-global-existing-fn-update.js",{"sha256":"95fa3436629b00b41027ac09c38698f81973bfc3f0da42cae5a17ce8bdee8680","kind":"existing-fn-update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-no-else-eval-global-existing-var-no-init.js",{"sha256":"cf1fe9e232ae228cbb12c1c347e9009905104a3a5877adbb7383169e9b7d7c6d","kind":"existing-var-no-init","probes":1,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-no-else-eval-global-existing-var-update.js",{"sha256":"4ac77e9ee69926a50e7ffcdda411c431c7a53d00b3ac2af0cd67b91b129bded3","kind":"existing-var-update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-no-else-eval-global-update.js",{"sha256":"a87c8596d71a1988bb4b7f2668e620c2660c75fbcffc91d65aefb273d2e34f81","kind":"update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-stmt-else-decl-eval-global-existing-block-fn-no-init.js",{"sha256":"d584fa899ec24be0ffd62b1724778d6650223b104935af40999da12ad7cf7ad1","kind":"existing-block-fn-no-init","probes":1,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-stmt-else-decl-eval-global-existing-block-fn-update.js",{"sha256":"bbf32bcbe4d887f01bfcf9fd759824cd68a4d2963360cd9e03379192c93d057d","kind":"existing-block-fn-update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-stmt-else-decl-eval-global-existing-fn-no-init.js",{"sha256":"1459fdb83b2cd342d5899eea5d3f260bbd916942db9b2040882ab4c1bf0ca328","kind":"existing-fn-no-init","probes":1,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-stmt-else-decl-eval-global-existing-fn-update.js",{"sha256":"0ef46a11f6eeafccd50240b977a40f113cc17666276c71ed45fb211f7f6672b3","kind":"existing-fn-update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-stmt-else-decl-eval-global-existing-var-no-init.js",{"sha256":"00895e7cbeedeaeed0d7a4d00b52677bcc661b08f0fcc787d7dc7458ec4491f9","kind":"existing-var-no-init","probes":1,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-stmt-else-decl-eval-global-existing-var-update.js",{"sha256":"b2564a5fcc47160cd8ac4b420f7c08043acfbace065de65bfd25a26d6af45590","kind":"existing-var-update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-stmt-else-decl-eval-global-update.js",{"sha256":"469eba73af49210502c20049314715f5b35bb950121c3a77e0ff4b1dd5c77ef8","kind":"update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-switch-case-eval-global-existing-block-fn-no-init.js",{"sha256":"d11c2de5cd37e44fad19fe712f6337221a139cdcdb15b845350a67bd207c54ee","kind":"existing-block-fn-no-init","probes":1,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-switch-case-eval-global-existing-block-fn-update.js",{"sha256":"b633c1ee617d92749c28e17202ded69770022e017c7905114919d1efc41b980d","kind":"existing-block-fn-update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-switch-case-eval-global-existing-fn-no-init.js",{"sha256":"56e1d8040edc8b59ede9b6a4e8504e5b14da2e5e645fe21a99f34a7f76a7bcc0","kind":"existing-fn-no-init","probes":1,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-switch-case-eval-global-existing-fn-update.js",{"sha256":"f5759c7f6b8846f395fe4342c3a1275066222fa91947a5c161217bce5b92222e","kind":"existing-fn-update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-switch-case-eval-global-existing-var-no-init.js",{"sha256":"d0f13442adaedd60a5051fbc7bdf3716d7908e84915942a98ae277be54d9c786","kind":"existing-var-no-init","probes":1,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-switch-case-eval-global-existing-var-update.js",{"sha256":"e11d6ccc7012edd42b9e472723720494703086307235514d5b3a7a8242cf5257","kind":"existing-var-update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-switch-case-eval-global-update.js",{"sha256":"45eb178819b5b0576088fb12cc0ad24a71fa63201d610d40651d4adf747a9568","kind":"update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-switch-dflt-eval-global-existing-block-fn-no-init.js",{"sha256":"1baac9aff12565d8a869242c3186ae07d1e5decd6026f203c23d9826cd19efde","kind":"existing-block-fn-no-init","probes":1,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-switch-dflt-eval-global-existing-block-fn-update.js",{"sha256":"e0c723780cbee51eeecb588086c65ef257ea0496c4eed9021526bc8804b5ab3f","kind":"existing-block-fn-update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-switch-dflt-eval-global-existing-fn-no-init.js",{"sha256":"51dfbc79b8f76687d93785e248df8b81283332a9e321c8055068b430220546c5","kind":"existing-fn-no-init","probes":1,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-switch-dflt-eval-global-existing-fn-update.js",{"sha256":"31e2a777cf45fb5c7207f6ed578005f898f03116d8fcf30870a1ec88087c253a","kind":"existing-fn-update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-switch-dflt-eval-global-existing-var-no-init.js",{"sha256":"894fda360501ad10c3c1f28aae7964c6a48e75aae50709c1980c4b70ca150d16","kind":"existing-var-no-init","probes":1,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-switch-dflt-eval-global-existing-var-update.js",{"sha256":"e201bc50a90caef8aa848ba7222d377c9a3a66140c71f31acd1d3cb8ce42bddb","kind":"existing-var-update","probes":2,"caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-switch-dflt-eval-global-update.js",{"sha256":"2b0b06115025d821116e63aad8628cb063fea775ed6aeb8f8dde711ed32599e4","kind":"update","probes":2,"caller":false,"alternate":false}],
]);

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
]);

const sameList = (a,b) => Array.isArray(a) && a.length === b.length &&
  b.every((x,i) => a[i] === x);
const checked = new WeakSet();
const hash = text => createHash("sha256").update(text).digest("hex");

export function permitsEval(row,profile) {
  const spec = cases.get(row.path);
  return profile === "annexEval" && spec !== undefined &&
    row.phase === "positive" && row.type === null && row.sha256 === spec.sha256 &&
    sameList(row.flags,["generated","noStrict"]) && sameList(row.includes,[]) &&
    sameList(row.modes,["sloppy"]) && sameList(row.harness,[...helpers.keys()]);
}

export function verifyEval(row,profile,harness) {
  if (profile !== "annexEval") return false;
  assert.ok(permitsEval(row,profile),row.path);
  for (const [name,digest] of helpers) {
    const text = harness.get(name);
    assert.equal(typeof text,"string",name);
    assert.equal(hash(text),digest,name);
  }
  checked.add(row);
  return true;
}


const slots = ["init","after","updated","f","_f"];
const saved = new Map([
  ["existing-block-fn-no-init",["init",undefined]],
  ["existing-fn-no-init",["init","outer declaration"]],
  ["existing-var-no-init",["init",123]],
  ["existing-block-fn-update",["updated","second declaration"]],
  ["existing-fn-update",["after","inner declaration"]],
  ["existing-var-update",["after","function declaration"]],
  ["update",["after","declaration"]],
]);

function expectData(path,obj,key,value,writable,enumerable,configurable) {
  const d = Object.getOwnPropertyDescriptor(obj,key);
  assert.ok(d && Object.hasOwn(d,"value"),path);
  assert.equal(d.writable,writable,path);
  assert.equal(d.enumerable,enumerable,path);
  assert.equal(d.configurable,configurable,path);
  assert.equal(d.value,value,path);
}

// The original assertions make all required function calls. Inspect their
// descriptors without executing a second user invocation.
function ordinary(path,f,functionProto,objectProto) {
  assert.equal(typeof f,"function",path);
  assert.equal(Object.getPrototypeOf(f),functionProto,path);
  expectData(path,f,"name","f",false,false,true);
  expectData(path,f,"length",0,false,false,true);
  expectData(path,f,"prototype",f.prototype,true,false,false);
  assert.equal(Object.getPrototypeOf(f.prototype),objectProto,path);
  expectData(path,f.prototype,"constructor",f,true,false,true);
}

export const observer = makeObserver(cases,(ctx,row,mode,spec) => {
  const {path} = row;
  assert.equal(mode,"sloppy",path);
  assert.ok(checked.has(row) && permitsEval(row,"annexEval"),path);
  for (const slot of slots) assert.equal(slot in ctx,false,path);
  const evaluator = ctx.eval;
  const functionProto = ctx.Function.prototype;
  const objectProto = ctx.Object.prototype;
  const clean = noFailure(ctx,path);
  const [slot,value] = saved.get(spec.kind);
  const probes = [[value,value]];
  if (spec.probes === 2) probes.unshift(["function","function"]);
  assert.equal(probes.length,spec.probes,path);
  const complete = sameChecks(ctx,path,probes);
  return result => {
    clean();
    complete();
    assert.equal(result,undefined,path);
    assert.equal(ctx.eval,evaluator,path);
    const expected = new Set();
    if (spec.caller) {
      expected.add(slot);
      const fn = typeof value === "string";
      expectData(path,ctx,slot,fn ? ctx[slot] : value,true,true,false);
      if (fn) ordinary(path,ctx[slot],functionProto,objectProto);
    } else {
      expected.add("f");
      const replaced = spec.kind === "existing-var-update";
      const scriptBinding = replaced || spec.kind === "existing-block-fn-update";
      expectData(path,ctx,"f",replaced ? 123 : ctx.f,true,true,!scriptBinding);
      if (!replaced) ordinary(path,ctx.f,functionProto,objectProto);
      if (spec.alternate) {
        expected.add("_f");
        expectData(path,ctx,"_f",undefined,true,true,true);
      }
    }
    for (const name of slots) assert.equal(name in ctx,expected.has(name),path);
  };
});
