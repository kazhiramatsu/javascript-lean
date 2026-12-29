import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";
import { makeObserver, noFailure, bindings, sameChecks } from "./try-flow.mjs";
import { ordinary } from "./annex-eval-common.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/annexB/language/function-code/block-decl-func-existing-block-fn-no-init.js",{"sha256":"cccde6079c7eed23249455a01952384b4f8688a617e57e2bff50df425c32a170","profile":"annexScript","kind":"existing-block-fn-no-init","probes":1}],
  ["test/annexB/language/function-code/block-decl-func-existing-block-fn-update.js",{"sha256":"f9e80b0bd51baf7255cb3a5853f2d2a9ad53756dc6b01dd302aecb0e95fef582","profile":"annexScript","kind":"existing-block-fn-update","probes":2}],
  ["test/annexB/language/function-code/block-decl-func-existing-fn-no-init.js",{"sha256":"9bf42c93fac85a3ff157398ded96f00aa3c012c976e678439ab147df096b91e7","profile":"annexScript","kind":"existing-fn-no-init","probes":1}],
  ["test/annexB/language/function-code/block-decl-func-existing-fn-update.js",{"sha256":"4166b2031160e974e6cfd63147cb64cbad73ff4a1b00833e1de3e52cd7e7d291","profile":"annexScript","kind":"existing-fn-update","probes":2}],
  ["test/annexB/language/function-code/block-decl-func-existing-var-no-init.js",{"sha256":"907aa1e25880bfb5a0278547f06449a58b31c77160cb2986a34d313e1b293f98","profile":"annexScript","kind":"existing-var-no-init","probes":1}],
  ["test/annexB/language/function-code/block-decl-func-existing-var-update.js",{"sha256":"5ed8dcd65506e4d0b5be8d0b8123f7bace54c8c907ab36f2af2ea854062fe5ae","profile":"annexScript","kind":"existing-var-update","probes":2}],
  ["test/annexB/language/function-code/block-decl-func-update.js",{"sha256":"8a690572e19921004cba1372c40e1131f7849c9a570fefba1262d2415829c82f","profile":"annexScript","kind":"update","probes":2}],
  ["test/annexB/language/function-code/if-decl-else-decl-a-func-existing-block-fn-no-init.js",{"sha256":"15f5962f9effe4036f7a616c3d3d988c5ec139bd4c90c18bfdb9c8bc1cd4c246","profile":"annexScript","kind":"existing-block-fn-no-init","probes":1}],
  ["test/annexB/language/function-code/if-decl-else-decl-a-func-existing-block-fn-update.js",{"sha256":"a494ab2b1ffc6b1754ce845e65171f57d961b9aaff01ba98cda06a8cbdb53e29","profile":"annexScript","kind":"existing-block-fn-update","probes":2}],
  ["test/annexB/language/function-code/if-decl-else-decl-a-func-existing-fn-no-init.js",{"sha256":"417c8183ee0976a922fefd9172aa3dbe68f3ef1ce4e6f5568390ded1ba4e6d57","profile":"annexScript","kind":"existing-fn-no-init","probes":1}],
  ["test/annexB/language/function-code/if-decl-else-decl-a-func-existing-fn-update.js",{"sha256":"3084fc9c358ddd2fb4ecafd409f06c1f07af07d364ec00231b35f2b632dd6356","profile":"annexScript","kind":"existing-fn-update","probes":2}],
  ["test/annexB/language/function-code/if-decl-else-decl-a-func-existing-var-no-init.js",{"sha256":"9773086f79fbb6ace461f6caca6bef43715ce7ff31c4e418553b881653209197","profile":"annexScript","kind":"existing-var-no-init","probes":1}],
  ["test/annexB/language/function-code/if-decl-else-decl-a-func-existing-var-update.js",{"sha256":"80128056b3d5036bf47688593762a3299debb27e0b4128ba9e147ea096a1dbd4","profile":"annexScript","kind":"existing-var-update","probes":2}],
  ["test/annexB/language/function-code/if-decl-else-decl-a-func-update.js",{"sha256":"c11daf99c27f7fa8c19fbaa535f2db684bc3822d927e46ac2192c9d962853712","profile":"annexScript","kind":"update","probes":2}],
  ["test/annexB/language/function-code/if-decl-else-decl-b-func-existing-block-fn-no-init.js",{"sha256":"d9e24530ac20efc9f6ba73518b66cf483d7fd81cea70bc31310f5260c8df1663","profile":"annexScript","kind":"existing-block-fn-no-init","probes":1}],
  ["test/annexB/language/function-code/if-decl-else-decl-b-func-existing-block-fn-update.js",{"sha256":"ee9568bd60cce6821a1b1207b2d2c94cd1e81f64d5e8637edb8e6fd811797de7","profile":"annexScript","kind":"existing-block-fn-update","probes":2}],
  ["test/annexB/language/function-code/if-decl-else-decl-b-func-existing-fn-no-init.js",{"sha256":"ccd95922fd6c784012f7299445f0859db04812232a2266dd90070b026244bbf5","profile":"annexScript","kind":"existing-fn-no-init","probes":1}],
  ["test/annexB/language/function-code/if-decl-else-decl-b-func-existing-fn-update.js",{"sha256":"f097ac6b3180a6a770b88aebdb5df4d08e30819863295b7bb4feb4e4b262eae9","profile":"annexScript","kind":"existing-fn-update","probes":2}],
  ["test/annexB/language/function-code/if-decl-else-decl-b-func-existing-var-no-init.js",{"sha256":"85f33a1b129c9b5d3e2bbce22d986c204b6f675b900997ce3b36bdbe9225a666","profile":"annexScript","kind":"existing-var-no-init","probes":1}],
  ["test/annexB/language/function-code/if-decl-else-decl-b-func-existing-var-update.js",{"sha256":"ff0f02ba5cd677a1136468d0ab690a6c045c70d78d63addc88c2e795a03434a3","profile":"annexScript","kind":"existing-var-update","probes":2}],
  ["test/annexB/language/function-code/if-decl-else-decl-b-func-update.js",{"sha256":"6b0155f931ded5fcf1a26f4885fe2521bf461f06c4752da576798430abf2c29b","profile":"annexScript","kind":"update","probes":2}],
  ["test/annexB/language/function-code/if-decl-else-stmt-func-existing-block-fn-no-init.js",{"sha256":"4aaa379a7cd6fd47b1b517962a16099cb56ce5d363af1099b9386bb54ee2501d","profile":"annexScript","kind":"existing-block-fn-no-init","probes":1}],
  ["test/annexB/language/function-code/if-decl-else-stmt-func-existing-block-fn-update.js",{"sha256":"67dbc7ee47f41f4572e9e47b8318f0c96e9c3c02ab790421e31c3cad92872178","profile":"annexScript","kind":"existing-block-fn-update","probes":2}],
  ["test/annexB/language/function-code/if-decl-else-stmt-func-existing-fn-no-init.js",{"sha256":"103bdea038fc86a4d3ee7f755c05748373273a0d28b0177b29b35eb7a497a241","profile":"annexScript","kind":"existing-fn-no-init","probes":1}],
  ["test/annexB/language/function-code/if-decl-else-stmt-func-existing-fn-update.js",{"sha256":"ce5fdd66f5d14f75e5dc5da2c7932402dfad624c959877592688ce5b9087d238","profile":"annexScript","kind":"existing-fn-update","probes":2}],
  ["test/annexB/language/function-code/if-decl-else-stmt-func-existing-var-no-init.js",{"sha256":"53656c659521db8eed1c00a2787a7b793504400dcb47e472f70434a7e1ec0a3f","profile":"annexScript","kind":"existing-var-no-init","probes":1}],
  ["test/annexB/language/function-code/if-decl-else-stmt-func-existing-var-update.js",{"sha256":"be5b70a7355e592a9d4d2f396ede3b2d913d7470a4dd1bf711c133dc9479017d","profile":"annexScript","kind":"existing-var-update","probes":2}],
  ["test/annexB/language/function-code/if-decl-else-stmt-func-update.js",{"sha256":"3e9c7f1e6d5eb6fbcf0d1920770d8a9fd8dc3020c41a5f7ce18cf727f6c7ac79","profile":"annexScript","kind":"update","probes":2}],
  ["test/annexB/language/function-code/if-decl-no-else-func-existing-block-fn-no-init.js",{"sha256":"9701394631e2e3f43fb4a8ef58eaac1663256665e0d1ce3ed1711ebee2b2eba9","profile":"annexScript","kind":"existing-block-fn-no-init","probes":1}],
  ["test/annexB/language/function-code/if-decl-no-else-func-existing-block-fn-update.js",{"sha256":"80d6b657e9c995c44a3eca0608e38b16a05e4324507a3da3ba921e5b5ae6be63","profile":"annexScript","kind":"existing-block-fn-update","probes":2}],
  ["test/annexB/language/function-code/if-decl-no-else-func-existing-fn-no-init.js",{"sha256":"5138900720a723ea8b9a504ee9ecfb7be1b6236fb4fd9095974e22c457175bb4","profile":"annexScript","kind":"existing-fn-no-init","probes":1}],
  ["test/annexB/language/function-code/if-decl-no-else-func-existing-fn-update.js",{"sha256":"520b27c5fd6c240ad12a0d5c7264493ced24530382076cc05aa810a7b5b54557","profile":"annexScript","kind":"existing-fn-update","probes":2}],
  ["test/annexB/language/function-code/if-decl-no-else-func-existing-var-no-init.js",{"sha256":"c14ae23aa731f47c181812b2d18b07794a2d3d9f6331d9997b5ad8f4725be64d","profile":"annexScript","kind":"existing-var-no-init","probes":1}],
  ["test/annexB/language/function-code/if-decl-no-else-func-existing-var-update.js",{"sha256":"d45208a9af22da464b74d41407c3ccbd323ade3ae7a567af9b6860056a700d6f","profile":"annexScript","kind":"existing-var-update","probes":2}],
  ["test/annexB/language/function-code/if-decl-no-else-func-update.js",{"sha256":"fcb20fcf0eccbc08411c7522f19dbbbc03b6fa0122fc955f2fd17648ceb33c01","profile":"annexScript","kind":"update","probes":2}],
  ["test/annexB/language/function-code/if-stmt-else-decl-func-existing-block-fn-no-init.js",{"sha256":"211342c3ca17936de201be83ab8b1091ff71da4e2ae4632027e2239371fbd78e","profile":"annexScript","kind":"existing-block-fn-no-init","probes":1}],
  ["test/annexB/language/function-code/if-stmt-else-decl-func-existing-block-fn-update.js",{"sha256":"52103198763bd0c36ac76c75ba83f9bb5ea9c5b8536d8f84e0e2555d7672ec4f","profile":"annexScript","kind":"existing-block-fn-update","probes":2}],
  ["test/annexB/language/function-code/if-stmt-else-decl-func-existing-fn-no-init.js",{"sha256":"7d706e4e785671800c7da3846c85aad42671bf6fa23c1415bbdce70448363b46","profile":"annexScript","kind":"existing-fn-no-init","probes":1}],
  ["test/annexB/language/function-code/if-stmt-else-decl-func-existing-fn-update.js",{"sha256":"32272aefdbcbe77243d5106969295f77f239fb79bee521eae208487b43a949e1","profile":"annexScript","kind":"existing-fn-update","probes":2}],
  ["test/annexB/language/function-code/if-stmt-else-decl-func-existing-var-no-init.js",{"sha256":"7e2842f330c109deb264535f0bcef51dae6ee1b94ef7173ae0677eeba4909b0f","profile":"annexScript","kind":"existing-var-no-init","probes":1}],
  ["test/annexB/language/function-code/if-stmt-else-decl-func-existing-var-update.js",{"sha256":"8c1f46aa116aa5ce50f9b735becac09900a42be56e838fc9334b933307633aa8","profile":"annexScript","kind":"existing-var-update","probes":2}],
  ["test/annexB/language/function-code/if-stmt-else-decl-func-update.js",{"sha256":"a19e5221f17f72098c980532b64d20e0912da8c436721e2a832d36754c6590dc","profile":"annexScript","kind":"update","probes":2}],
  ["test/annexB/language/function-code/switch-case-func-existing-block-fn-no-init.js",{"sha256":"e296631458e6eda902fb259614d4423c3ccd277f6cf774be95977b28b7aa55a8","profile":"annexScript","kind":"existing-block-fn-no-init","probes":1}],
  ["test/annexB/language/function-code/switch-case-func-existing-block-fn-update.js",{"sha256":"e4b0beb00b02a78f8ba839da8f820e2d50c92c4627871b7060ebb8d71ae8d383","profile":"annexScript","kind":"existing-block-fn-update","probes":2}],
  ["test/annexB/language/function-code/switch-case-func-existing-fn-no-init.js",{"sha256":"2973aa0572b0577f0bfbcdae0cd6f13504bab10c845fe41c43823757dbac5efa","profile":"annexScript","kind":"existing-fn-no-init","probes":1}],
  ["test/annexB/language/function-code/switch-case-func-existing-fn-update.js",{"sha256":"9e1ecf4904be417e33845711440aa7db79ca84e6ee4ec7d575e1b6e479ace5e9","profile":"annexScript","kind":"existing-fn-update","probes":2}],
  ["test/annexB/language/function-code/switch-case-func-existing-var-no-init.js",{"sha256":"4fbfd829d84ab1b2f6f3ef2b22c7fa1ed4f724d931a1f936a245fc133d6bf87b","profile":"annexScript","kind":"existing-var-no-init","probes":1}],
  ["test/annexB/language/function-code/switch-case-func-existing-var-update.js",{"sha256":"813c2ae055e07aeadeba3bc95f0ca59c67264f5cd44274ca774d43cf28a1a033","profile":"annexScript","kind":"existing-var-update","probes":2}],
  ["test/annexB/language/function-code/switch-case-func-update.js",{"sha256":"56280010b3cceff57c9296e25dc8c03cb48959973cb9d18bb7976394006e20ae","profile":"annexScript","kind":"update","probes":2}],
  ["test/annexB/language/function-code/switch-dflt-func-existing-block-fn-no-init.js",{"sha256":"82154059bcdba5fdc51846405fd13c928e926545c34711a99bde6b919f522e3f","profile":"annexScript","kind":"existing-block-fn-no-init","probes":1}],
  ["test/annexB/language/function-code/switch-dflt-func-existing-block-fn-update.js",{"sha256":"a2b7079aafa4503747f37bc65f1fe40a1b0ea52d84e9bf0565bfb978b2786bb6","profile":"annexScript","kind":"existing-block-fn-update","probes":2}],
  ["test/annexB/language/function-code/switch-dflt-func-existing-fn-no-init.js",{"sha256":"7d7ef258199b06581695a37b6e7921d672674d22f426dad029c97a52e1c632e4","profile":"annexScript","kind":"existing-fn-no-init","probes":1}],
  ["test/annexB/language/function-code/switch-dflt-func-existing-fn-update.js",{"sha256":"374e5f8887da568876bdf05ded5fabe278e4624d4283059b46548d425100cff0","profile":"annexScript","kind":"existing-fn-update","probes":2}],
  ["test/annexB/language/function-code/switch-dflt-func-existing-var-no-init.js",{"sha256":"a31a165bef86d5b007e92d25a3203c82c4a14068816048cd2cf34654c73c2926","profile":"annexScript","kind":"existing-var-no-init","probes":1}],
  ["test/annexB/language/function-code/switch-dflt-func-existing-var-update.js",{"sha256":"89eb6ba5ef7d4f7b06b67ce3c0ce2c271c130a0263af6ce1af3b290704228ed6","profile":"annexScript","kind":"existing-var-update","probes":2}],
  ["test/annexB/language/function-code/switch-dflt-func-update.js",{"sha256":"e75015e8277e5ea49c8f9a8c47b80a4752f035171e49ce987fa906a7e440adb9","profile":"annexScript","kind":"update","probes":2}],
  ["test/annexB/language/global-code/block-decl-global-existing-block-fn-no-init.js",{"sha256":"9055958a74f1c844c46086677dd805bb33ac226f3bbdb842fadf84affd190d66","profile":"annexScriptCompletion","kind":"existing-block-fn-no-init","probes":1}],
  ["test/annexB/language/global-code/block-decl-global-existing-block-fn-update.js",{"sha256":"faff299f243f17f169e25814af4b0ba56c34bba59b15bc3b5eea7541b1d829ab","profile":"annexScript","kind":"existing-block-fn-update","probes":2}],
  ["test/annexB/language/global-code/block-decl-global-existing-fn-no-init.js",{"sha256":"68f09425cea26ca60b5cc3e5abd4cf27fbc6b749469c8ab929a1ef6faeda46cc","profile":"annexScriptCompletion","kind":"existing-fn-no-init","probes":1}],
  ["test/annexB/language/global-code/block-decl-global-existing-fn-update.js",{"sha256":"539b2a6139adcdc0c3e3a430a882f2f88249256c1eb5da8fe890b8c7ad5689e3","profile":"annexScript","kind":"existing-fn-update","probes":2}],
  ["test/annexB/language/global-code/block-decl-global-existing-var-no-init.js",{"sha256":"5114d76695b1d49252c19f09bd0334674475ee432eed052215d02b7ea1076236","profile":"annexScriptCompletion","kind":"existing-var-no-init","probes":1}],
  ["test/annexB/language/global-code/block-decl-global-existing-var-update.js",{"sha256":"97c3202e44db3190dc9b4f2de12898df13f8fe8e3165f900142e9ec9a1500525","profile":"annexScript","kind":"existing-var-update","probes":2}],
  ["test/annexB/language/global-code/block-decl-global-update.js",{"sha256":"f776b14fb4e2ac874f59a54e1763f1102558e47503dbbef757c0bb15fb792a88","profile":"annexScript","kind":"update","probes":2}],
  ["test/annexB/language/global-code/if-decl-else-decl-a-global-existing-block-fn-no-init.js",{"sha256":"40a5454b8187f08e57a637433f0de3435bcfdacae51a277395d31ba95268bb81","profile":"annexScriptCompletion","kind":"existing-block-fn-no-init","probes":1}],
  ["test/annexB/language/global-code/if-decl-else-decl-a-global-existing-block-fn-update.js",{"sha256":"ddd17b80312828eb5c71ea1fe2b13da5253a65cdb07e4cd6c036b903f5daf19e","profile":"annexScript","kind":"existing-block-fn-update","probes":2}],
  ["test/annexB/language/global-code/if-decl-else-decl-a-global-existing-fn-no-init.js",{"sha256":"fea85c9b0693f6f7420cc24ea5b6d59d22bd936af66ff4c7aba3f2740e975622","profile":"annexScriptCompletion","kind":"existing-fn-no-init","probes":1}],
  ["test/annexB/language/global-code/if-decl-else-decl-a-global-existing-fn-update.js",{"sha256":"9b53d0889d59f6d4de3b9800af18f6f6ce56a507e59576739edfb1c76272d5c4","profile":"annexScript","kind":"existing-fn-update","probes":2}],
  ["test/annexB/language/global-code/if-decl-else-decl-a-global-existing-var-no-init.js",{"sha256":"d12d3e51c718398e4386929d1a17906b0be31ff240fc9833f9a36e108206e91e","profile":"annexScriptCompletion","kind":"existing-var-no-init","probes":1}],
  ["test/annexB/language/global-code/if-decl-else-decl-a-global-existing-var-update.js",{"sha256":"bc9426fe96da67039c703c57067bbf762053a843fee650a5dd35cc2ca3fc8425","profile":"annexScript","kind":"existing-var-update","probes":2}],
  ["test/annexB/language/global-code/if-decl-else-decl-a-global-update.js",{"sha256":"ed32855aa2860e00eb44194d3c30f54e081fba8830a0f09ffbebdef9f4f3e59f","profile":"annexScript","kind":"update","probes":2}],
  ["test/annexB/language/global-code/if-decl-else-decl-b-global-existing-block-fn-no-init.js",{"sha256":"2c264219d7919b8f5af805a62c4f639e6dc184c85e0c821406bb61107cc1b6d1","profile":"annexScriptCompletion","kind":"existing-block-fn-no-init","probes":1}],
  ["test/annexB/language/global-code/if-decl-else-decl-b-global-existing-block-fn-update.js",{"sha256":"b0059fa631540da84daa26b436e67116ed9bec0602879311c86fd8b0082fc858","profile":"annexScript","kind":"existing-block-fn-update","probes":2}],
  ["test/annexB/language/global-code/if-decl-else-decl-b-global-existing-fn-no-init.js",{"sha256":"f02eec95f2f1990a76d5e062636e9427adf42560f16bc274873b08351d9cb5b4","profile":"annexScriptCompletion","kind":"existing-fn-no-init","probes":1}],
  ["test/annexB/language/global-code/if-decl-else-decl-b-global-existing-fn-update.js",{"sha256":"a107c6787f8b7839e69830e733c9163b6a44821129e910d0f44e3dc837dd58f0","profile":"annexScript","kind":"existing-fn-update","probes":2}],
  ["test/annexB/language/global-code/if-decl-else-decl-b-global-existing-var-no-init.js",{"sha256":"4bebb30f010cab712d50ec180be3b7d5be4ada8a73245fa96a19e486fa439b46","profile":"annexScriptCompletion","kind":"existing-var-no-init","probes":1}],
  ["test/annexB/language/global-code/if-decl-else-decl-b-global-existing-var-update.js",{"sha256":"243d35e2809ddcd8a237b9e893dfcb815d7a39f74061db71e6e073cc2cd5121b","profile":"annexScript","kind":"existing-var-update","probes":2}],
  ["test/annexB/language/global-code/if-decl-else-decl-b-global-update.js",{"sha256":"e038bccf9832435fbb82e837bc3afc378ae94c24c62b96f5ffa1d40fdfd85ee9","profile":"annexScript","kind":"update","probes":2}],
  ["test/annexB/language/global-code/if-decl-else-stmt-global-existing-block-fn-no-init.js",{"sha256":"b933dea6807f95b84201199477ec716287d69a119be31f23125e8140d3977fc6","profile":"annexScriptCompletion","kind":"existing-block-fn-no-init","probes":1}],
  ["test/annexB/language/global-code/if-decl-else-stmt-global-existing-block-fn-update.js",{"sha256":"4ca2c00e746d85ba55ecbe839455778de2141292f402322d6437d3ef614cb098","profile":"annexScript","kind":"existing-block-fn-update","probes":2}],
  ["test/annexB/language/global-code/if-decl-else-stmt-global-existing-fn-no-init.js",{"sha256":"cf522a7f28f9f527700c4f5af48f2e53cdc262536917f9610a37a81a798eb2ee","profile":"annexScriptCompletion","kind":"existing-fn-no-init","probes":1}],
  ["test/annexB/language/global-code/if-decl-else-stmt-global-existing-fn-update.js",{"sha256":"aa92b35acf0842ce9011eee8d745592dcc4ac19bf5ebadab8be0399bbe518337","profile":"annexScript","kind":"existing-fn-update","probes":2}],
  ["test/annexB/language/global-code/if-decl-else-stmt-global-existing-var-no-init.js",{"sha256":"d2e294756f62354bea36258c4a830fdfb6a6c4145bdfe3d86e6c52bf61da6123","profile":"annexScriptCompletion","kind":"existing-var-no-init","probes":1}],
  ["test/annexB/language/global-code/if-decl-else-stmt-global-existing-var-update.js",{"sha256":"8908e69e724fcb76c48409b623691f6a87c2ff75d6e2ca1a1c4fcd4e696ede2c","profile":"annexScript","kind":"existing-var-update","probes":2}],
  ["test/annexB/language/global-code/if-decl-else-stmt-global-update.js",{"sha256":"83250a958462bd9810258d4219b5b2fe3d2f12aed178688fc06f57d51fd5c1d1","profile":"annexScript","kind":"update","probes":2}],
  ["test/annexB/language/global-code/if-decl-no-else-global-existing-block-fn-no-init.js",{"sha256":"39f1b312e60859eff6f37f44937b9a6e47bb6ba0c1183d026f53d81aefb8d5d6","profile":"annexScriptCompletion","kind":"existing-block-fn-no-init","probes":1}],
  ["test/annexB/language/global-code/if-decl-no-else-global-existing-block-fn-update.js",{"sha256":"3c98b5b2c42ac10ffc1b386e32109cb8bdbd2179a04783ddcf6e12a8e3be3d30","profile":"annexScript","kind":"existing-block-fn-update","probes":2}],
  ["test/annexB/language/global-code/if-decl-no-else-global-existing-fn-no-init.js",{"sha256":"1186df4a9486fd3a06c05b10eb6b6da6343cff6aed090454dd73b63a2a5e59bd","profile":"annexScriptCompletion","kind":"existing-fn-no-init","probes":1}],
  ["test/annexB/language/global-code/if-decl-no-else-global-existing-fn-update.js",{"sha256":"6b8b5f749dab5e9ec6a38c8565ec088b9fba4c5a40a9362785d31445d88e29a6","profile":"annexScript","kind":"existing-fn-update","probes":2}],
  ["test/annexB/language/global-code/if-decl-no-else-global-existing-var-no-init.js",{"sha256":"bf36406081ec7b1f0d7023515e015a409b49d54dc2782b2321d98f740171fa23","profile":"annexScriptCompletion","kind":"existing-var-no-init","probes":1}],
  ["test/annexB/language/global-code/if-decl-no-else-global-existing-var-update.js",{"sha256":"47ad0f338f214f5d7955ef352e440e9b42bcd8f7e0ee5a544ae510c52ce01bc0","profile":"annexScript","kind":"existing-var-update","probes":2}],
  ["test/annexB/language/global-code/if-decl-no-else-global-update.js",{"sha256":"70bf27b4197a72ee66558c8a7358562e49554adc50430cddc8d9a49e8f88a484","profile":"annexScript","kind":"update","probes":2}],
  ["test/annexB/language/global-code/if-stmt-else-decl-global-existing-block-fn-no-init.js",{"sha256":"e376686ed1268ad4b1ef280a6243f9e5e6e1e871b10412b2e65c28aaaa555cdc","profile":"annexScriptCompletion","kind":"existing-block-fn-no-init","probes":1}],
  ["test/annexB/language/global-code/if-stmt-else-decl-global-existing-block-fn-update.js",{"sha256":"f3000c63e963c388d6a8459878897f9a8fefc30218151658b6930cc606fc574d","profile":"annexScript","kind":"existing-block-fn-update","probes":2}],
  ["test/annexB/language/global-code/if-stmt-else-decl-global-existing-fn-no-init.js",{"sha256":"9ff7b4f0735d59a527ea1db8d2123342c7b8adedf7d604fa044317821a29000c","profile":"annexScriptCompletion","kind":"existing-fn-no-init","probes":1}],
  ["test/annexB/language/global-code/if-stmt-else-decl-global-existing-fn-update.js",{"sha256":"bd85859d888f645fb7c807e3694d457e5068920e2e96b050f5b1bab4c239314d","profile":"annexScript","kind":"existing-fn-update","probes":2}],
  ["test/annexB/language/global-code/if-stmt-else-decl-global-existing-var-no-init.js",{"sha256":"642faeaf82f2c284d74eb3d3625be2df642e24e661011600285ce65311af1745","profile":"annexScriptCompletion","kind":"existing-var-no-init","probes":1}],
  ["test/annexB/language/global-code/if-stmt-else-decl-global-existing-var-update.js",{"sha256":"04e5e5c12c565985bf19f280c0ef1202fc82f605caa128463b35ccba50155613","profile":"annexScript","kind":"existing-var-update","probes":2}],
  ["test/annexB/language/global-code/if-stmt-else-decl-global-update.js",{"sha256":"a47ce396ab4f187566be6e473ea32061481cc45541f7c1e6296e35f5cc39a70e","profile":"annexScript","kind":"update","probes":2}],
  ["test/annexB/language/global-code/switch-case-global-existing-block-fn-no-init.js",{"sha256":"f14c503c63d52bbaf9823692071ef29edf6b385cb83d872d80214f558cf3af89","profile":"annexScriptCompletion","kind":"existing-block-fn-no-init","probes":1}],
  ["test/annexB/language/global-code/switch-case-global-existing-block-fn-update.js",{"sha256":"ebef76947d70910e50e9ac950839856de74e895c2bc36bd10264a0adc6ce9f8a","profile":"annexScript","kind":"existing-block-fn-update","probes":2}],
  ["test/annexB/language/global-code/switch-case-global-existing-fn-no-init.js",{"sha256":"1c4895796726f766f16cc910735244f3d332a5a8f5a6c9430a117b554a7d42f9","profile":"annexScriptCompletion","kind":"existing-fn-no-init","probes":1}],
  ["test/annexB/language/global-code/switch-case-global-existing-fn-update.js",{"sha256":"790d128cd2b0343e7fdb91c0ae99c8e7fe8b9fc3702aab007b861a9671686be6","profile":"annexScript","kind":"existing-fn-update","probes":2}],
  ["test/annexB/language/global-code/switch-case-global-existing-var-no-init.js",{"sha256":"14dbc73582bdb0c771ddd34a4b7e9b217975671ed5cdc3593f623d2cf0114b6c","profile":"annexScriptCompletion","kind":"existing-var-no-init","probes":1}],
  ["test/annexB/language/global-code/switch-case-global-existing-var-update.js",{"sha256":"7480f4e8e7a4626c1ceabf4558dac1cd08092eb39d8eef8e73901b528b184834","profile":"annexScript","kind":"existing-var-update","probes":2}],
  ["test/annexB/language/global-code/switch-case-global-update.js",{"sha256":"e7418a3a09eeb12a4a8550edb7073aa788d80bade852294c343eb430274a66f1","profile":"annexScript","kind":"update","probes":2}],
  ["test/annexB/language/global-code/switch-dflt-global-existing-block-fn-no-init.js",{"sha256":"7b78605ad73278eda14af827ea16701ba79a4f6248bba5ef5fc40e7c623bfb53","profile":"annexScriptCompletion","kind":"existing-block-fn-no-init","probes":1}],
  ["test/annexB/language/global-code/switch-dflt-global-existing-block-fn-update.js",{"sha256":"1df808cae0a4619b29f103c2761ab9160726a6ac46dd57a0bcd163ef6b0d0845","profile":"annexScript","kind":"existing-block-fn-update","probes":2}],
  ["test/annexB/language/global-code/switch-dflt-global-existing-fn-no-init.js",{"sha256":"e4337fb11617905f00c4f253f60c87e44c6c0ab81426b40e711418229151bc19","profile":"annexScriptCompletion","kind":"existing-fn-no-init","probes":1}],
  ["test/annexB/language/global-code/switch-dflt-global-existing-fn-update.js",{"sha256":"94e096365f0154160b2b9b8057d150762b03719c1806524ff0f5c0e5d03740bf","profile":"annexScript","kind":"existing-fn-update","probes":2}],
  ["test/annexB/language/global-code/switch-dflt-global-existing-var-no-init.js",{"sha256":"806356231e0fa12e16f29517a33651034042dadc7ab6e84aa022326666b93e41","profile":"annexScriptCompletion","kind":"existing-var-no-init","probes":1}],
  ["test/annexB/language/global-code/switch-dflt-global-existing-var-update.js",{"sha256":"64d7f10cd4ed1b6665d210c844dc4c2177d61b28f3a0f7228958f779923aabe1","profile":"annexScript","kind":"existing-var-update","probes":2}],
  ["test/annexB/language/global-code/switch-dflt-global-update.js",{"sha256":"62cfbd9f7d380068eb31f819d285409648970ad1c3e93deec4b961145e3f10b9","profile":"annexScript","kind":"update","probes":2}],
]);

const metadata = {flags:["generated","noStrict"],modes:["sloppy"]};
const profiles = new Map([["annexScript",metadata],["annexScriptCompletion",metadata]]);
export const {verifyEval,requireSource} = pinned(cases,profiles);

const expectedByKind = new Map([
  ["existing-block-fn-no-init",["init",undefined]],
  ["existing-fn-no-init",["init","outer declaration"]],
  ["existing-var-no-init",["init",123]],
  ["existing-block-fn-update",["updated","second declaration"]],
  ["existing-fn-update",["after","inner declaration"]],
  ["existing-var-update",["after","function declaration"]],
  ["update",["after","declaration"]]
]);

const slots = ["f","_f","after","updated","init"];
function install(ctx,row,mode,spec,source) {
  const {path} = row;
  requireSource(row,spec,source);
  assert.equal(mode,"sloppy",path);
  for (const name of slots) assert.equal(name in ctx,false,path);
  const fnProto = ctx.Function.prototype;
  const objProto = ctx.Object.prototype;
  const wrapped = path.includes("/function-code/");
  const clean = noFailure(ctx,path);
  const [slot,value] = expectedByKind.get(spec.kind);
  const probes = [[value,value]];
  if (spec.probes === 2) probes.unshift(["function","function"]);
  assert.equal(probes.length,spec.probes,path);
  const complete = sameChecks(ctx,path,probes);
  let old;
  if (!wrapped && spec.kind.endsWith("no-init")) {
    ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
      apply(fn,self,args) {
        old = ctx.f;
        if (typeof value === "string") ordinary(path,old,fnProto,objProto);
        else assert.equal(old,value,path);
        return Reflect.apply(fn,self,args);
      }
    });
  }
  return result => {
    clean();
    complete();
    const expected = new Map();
    if (wrapped) {
      if (typeof value === "string") ordinary(path,ctx[slot],fnProto,objProto);
      expected.set(slot,typeof value === "string" ? ctx[slot] : value);
    } else {
      const replaced = spec.kind === "existing-var-update";
      if (!replaced) ordinary(path,ctx.f,fnProto,objProto);
      expected.set("f",replaced ? 123 : ctx.f);
      if (spec.kind.endsWith("no-init")) assert.notEqual(ctx.f,old,path);
      if (path.includes("/if-decl-else-decl-")) expected.set("_f",undefined);
    }
    bindings(ctx,path,slots,expected);
    if (spec.profile === "annexScriptCompletion") {
      assert.equal(wrapped,false,path);
      assert.equal(typeof result,"function",path);
      assert.equal(result,ctx.f,path);
    } else {
      assert.equal(result,undefined,path);
    }
  };
}

function monitor(profile) {
  return makeObserver(new Map([...cases].filter(([,spec]) => spec.profile === profile)),install);
}
export const annexScript = monitor("annexScript");
export const annexScriptCompletion = monitor("annexScriptCompletion");

export function validateAnnexScriptCompletion(row) {
  const {path} = row;
  const spec = annexScriptCompletion.get(path);
  assert.ok(spec,path);
  assert.equal(row.sha256,spec.sha256,path);
  assert.deepEqual([row.phase,row.type,row.includes,row.flags,row.modes,row.features,row.harness],
    ["positive",null,[],metadata.flags,metadata.modes,[],["assert.js","sta.js"]],path);
  return spec;
}

// Diagnostics are checked independently and never enter the positive count.
export function observeAnnexScriptCompletion(selection,harness) {
  if (!selection.length) return 0;
  assert.equal(selection.length,annexScriptCompletion.paths.length);
  const observed = new Set();
  for (const {row,source} of selection) {
    const spec = validateAnnexScriptCompletion(row);
    const {path} = row;
    assert.ok(!observed.has(path),path);
    assert.equal(sha256(source),spec.sha256,path);
    assert.equal(verifyEval(row,"annexScriptCompletion",harness),false,path);
    const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
    for (const file of row.harness) {
      new Script(harness.get(file),{filename:file}).runInContext(ctx,{timeout:1000});
    }
    const complete = annexScriptCompletion.monitor(ctx,row,"sloppy",spec,source);
    complete(new Script(source,{filename:path}).runInContext(ctx,{timeout:1000}));
    observed.add(path);
  }
  return observed.size;
}
