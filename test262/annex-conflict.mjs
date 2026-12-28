import { createHash } from "node:crypto";
import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/annexB/language/eval-code/direct/func-block-decl-eval-func-skip-early-err-block.js",{"sha256":"a22aa9888f7d7bce4fc2245c0363df03bb6f3ac7867b0644c9074e46e94179cc","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-block-decl-eval-func-skip-early-err-for-in.js",{"sha256":"ac6e319fc4082be81f02272383a8a87f42e8fac6d032e48ddc4fa6e948e174be","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-block-decl-eval-func-skip-early-err-for-of.js",{"sha256":"97602012e4b5a95239f8baa4d6bb7e89a2b4b8376b5e1f3ddc8ce867fd185615","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-block-decl-eval-func-skip-early-err-for.js",{"sha256":"72d0b90fa22c923ddf1c58c7679074a393336205dc489545d2a8d3b97b559675","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-block-decl-eval-func-skip-early-err-switch.js",{"sha256":"324268b03d4f1e807e8f0966ee16f4f63e6d5f8bbda1c8e71a1530ed6ff0344b","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-block-decl-eval-func-skip-early-err-try.js",{"sha256":"52e6eb9a987d26471b3b959df722339ea9105916ff4e0f6795d3c1f104a267d9","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-decl-a-eval-func-skip-early-err-block.js",{"sha256":"a58250bbfcbbf2a118fdac301603654f143182e9fb937340461458c6ef5f8e99","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-decl-a-eval-func-skip-early-err-for-in.js",{"sha256":"640d5fd40d242ae7f18080fa5ba764c17221be848e3f259154e584d450da7fbe","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-decl-a-eval-func-skip-early-err-for-of.js",{"sha256":"0ac0d227aefa7dece628bfece51e525177430c207316d6898ac0dbb7c79c6def","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-decl-a-eval-func-skip-early-err-for.js",{"sha256":"b2f43e9ad01f47d2006d818228b78222281573b47113e82a9caf7059c4da798a","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-decl-a-eval-func-skip-early-err-switch.js",{"sha256":"4741ca708afc306218f5cae85404b6965316138dd5d16e59d915b11810efe4eb","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-decl-a-eval-func-skip-early-err-try.js",{"sha256":"e6b200651be61d2c567fbb21dbaa991680e3da836a868b5467fc204b8b18f36c","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-decl-b-eval-func-skip-early-err-block.js",{"sha256":"1452c62334f0730bb9d699495aa67ea04b295400287b745af5ef30d107c70472","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-decl-b-eval-func-skip-early-err-for-in.js",{"sha256":"0ba5d43f2d1ea2f751670049ee3ebeeee268de71e667039d4741d7e2c7f4a1bc","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-decl-b-eval-func-skip-early-err-for-of.js",{"sha256":"e3e2adcfbc2fbf1f6f3280090466078826ab43682278869596140ef6ef509007","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-decl-b-eval-func-skip-early-err-for.js",{"sha256":"b5d2e9c15f296c7dc552aef327787ac4da4cfb2efe0165633277cf9c88daaf2c","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-decl-b-eval-func-skip-early-err-switch.js",{"sha256":"8cb2af10dfc03b827c417e43becd0bfec995cc66a7d2c16fd3b119b7b8da0d02","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-decl-b-eval-func-skip-early-err-try.js",{"sha256":"521f0b2e7f727777bc915c06185c9b30755baa732140534e919ceec72d661bcd","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-stmt-eval-func-skip-early-err-block.js",{"sha256":"6f4581d8f12ff408557095a48064c033ec6903adbf4de6dbdd221af76cb1fe26","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-stmt-eval-func-skip-early-err-for-in.js",{"sha256":"db8b433908c2c77ff14f3e1e4eb6f31df22de53dd027c4ce67de209f15edbc51","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-stmt-eval-func-skip-early-err-for-of.js",{"sha256":"b03184b34294459992c7b80c079415ebed80209488f0638d1019b5621f67b89d","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-stmt-eval-func-skip-early-err-for.js",{"sha256":"1d159d113517e4a9aabe998dc29a38b07fafaa96aa172a82df6672ddc9cd3e47","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-stmt-eval-func-skip-early-err-switch.js",{"sha256":"bae892de9aabad052e7223cd6042282c0a61909a81e623d57b37345acd497018","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-stmt-eval-func-skip-early-err-try.js",{"sha256":"fd96be5e37dbedb4ef63184230675f46ba6ddaa8c6ce88a8ba04dbb6531466d1","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-no-else-eval-func-skip-early-err-block.js",{"sha256":"a9ddc3feb481c6f64da8efa04600b3abaf945d9aa8db7c28916fb32bcef95a48","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-no-else-eval-func-skip-early-err-for-in.js",{"sha256":"5ea52c8cbb399d4673eee9321d510c1b886df2721135e7440fcc4020fb52a4d1","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-no-else-eval-func-skip-early-err-for-of.js",{"sha256":"bc1402e0b3f433ce18da786d871914d0006037756e9c1c39fabda3092d681fb6","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-no-else-eval-func-skip-early-err-for.js",{"sha256":"3bfd78ac372e9b94d4322560fd53f6bd677594696c7b46d20a3e7cd56659c092","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-no-else-eval-func-skip-early-err-switch.js",{"sha256":"e993cd0a431bb8ec6bab1ab942c24c8723368d0b8d74015eacc4341bdee4b61a","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-no-else-eval-func-skip-early-err-try.js",{"sha256":"f5c10e721392b91ebbdc5baa24d1d37713f78d4281a1b8eaa7d42338f6be922c","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-stmt-else-decl-eval-func-skip-early-err-block.js",{"sha256":"92e5727d8e193703804647875df33a4166e7128e69fc12b8c60310c46df603a4","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-stmt-else-decl-eval-func-skip-early-err-for-in.js",{"sha256":"f0ceb4933b1eea1aed8bae9f70087e65f077766b51dfbf018d163544ae081eda","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-stmt-else-decl-eval-func-skip-early-err-for-of.js",{"sha256":"6e3c0617d5fdd94c57fcebf0d879b7818149e7adf2026d35bda9cc3863cb5f1d","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-stmt-else-decl-eval-func-skip-early-err-for.js",{"sha256":"4d3d31bbf8bccaf65db7e0f8c4b96c0eb7a46d26d937d6844a240af52fcbe5f8","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-stmt-else-decl-eval-func-skip-early-err-switch.js",{"sha256":"074b93b6f443f708a56637e373096c32897c21c574ceea765f6fb48b0ce346f1","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-stmt-else-decl-eval-func-skip-early-err-try.js",{"sha256":"bac01037f90ec3ca276f7e5a26875e449959d46b0577d690f83d427cdf6806a9","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-switch-case-eval-func-skip-early-err-block.js",{"sha256":"c08b9480222df01aaf74f4d5e999d9e221adb2e667ec9d36151d0e593af6b9c9","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-switch-case-eval-func-skip-early-err-for-in.js",{"sha256":"0159684efb33b7e13886e39f9c77a332d3935acf1aa8b73f44b96a6fbe588245","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-switch-case-eval-func-skip-early-err-for-of.js",{"sha256":"42caa6fe6137a43336ccf755bcf4cd2f79542e364e7bc8bf90efcbeb5d1edba3","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-switch-case-eval-func-skip-early-err-for.js",{"sha256":"fae39e2d065e41074a5ccab9d61b15a0259eb47722c3231e51e87e7b86b35766","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-switch-case-eval-func-skip-early-err-switch.js",{"sha256":"46dc16b641af1e5cccb4aa0beb8bc44949fe6ddd8273377f55f10504f33eaa8b","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-switch-case-eval-func-skip-early-err-try.js",{"sha256":"80d1f159fb53a412f4ddbb5a6d2580be117cb3798366d550418e4b1d359555d8","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-switch-dflt-eval-func-skip-early-err-block.js",{"sha256":"c758c43e09323308b75c62d449005bf61bf7a654acf130fc69c52b8b0abeef4d","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-switch-dflt-eval-func-skip-early-err-for-in.js",{"sha256":"ec263f6f7d912d91fca96ac40cdf8129c1b192a1405818a3022645e4912d286e","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-switch-dflt-eval-func-skip-early-err-for-of.js",{"sha256":"5bf5bb727df168b1dfec5e5a73d8491aa4c311a001a2883db9aaee2addc3affa","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-switch-dflt-eval-func-skip-early-err-for.js",{"sha256":"4c59c34a62e102f41a46518134c9f2fbb4215d5cc07a917fa4c2093b83a54437","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-switch-dflt-eval-func-skip-early-err-switch.js",{"sha256":"17b38d749f02f42b37edc2156ff8b9842a2eaed3aee453b5c4d58b47e3494cb8","alternate":false}],
  ["test/annexB/language/eval-code/direct/func-switch-dflt-eval-func-skip-early-err-try.js",{"sha256":"e677d805bde7f43fdc4acba7852cc7f8245d669370589a7a08b39edf03e9dafe","alternate":false}],
  ["test/annexB/language/eval-code/direct/global-block-decl-eval-global-skip-early-err-block.js",{"sha256":"77e79e607479c31a51e321304f26788e7933d63222dcb7e145e17665ff0f5268","alternate":false}],
  ["test/annexB/language/eval-code/direct/global-block-decl-eval-global-skip-early-err-for-in.js",{"sha256":"0a28eb4db4aeee46d0a09925312c820c7a4395774316e290f0fbbcd9d3875700","alternate":false}],
  ["test/annexB/language/eval-code/direct/global-block-decl-eval-global-skip-early-err-for-of.js",{"sha256":"3112ae6b18629b6a2ffd177942cef2b1a89034b246e662f8c075336be84d59a1","alternate":false}],
  ["test/annexB/language/eval-code/direct/global-block-decl-eval-global-skip-early-err-for.js",{"sha256":"2ff79f14a587ee87dc6cc6836eb08daeb9914e697c2f6b5346543cb062cb5639","alternate":false}],
  ["test/annexB/language/eval-code/direct/global-block-decl-eval-global-skip-early-err-switch.js",{"sha256":"70677d818bfc34ac5cc797704d38a5ff839d46cb91f7e099409df5f208362af4","alternate":false}],
  ["test/annexB/language/eval-code/direct/global-block-decl-eval-global-skip-early-err-try.js",{"sha256":"0f8cb51a2166eef856dc51eafa482b8ced56d01cca3991ef852ee76a241b52bf","alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-decl-a-eval-global-skip-early-err-block.js",{"sha256":"cd86ad72cc2e202eceb903eb37ce17cd5f5d0e31b163c130822c0e200ffc39cf","alternate":true}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-decl-a-eval-global-skip-early-err-for-in.js",{"sha256":"3fa371a971a62cf66170340929332945a7eedcdb8f645417bf3386f47d3bb603","alternate":true}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-decl-a-eval-global-skip-early-err-for-of.js",{"sha256":"6ae4473a71b2f6c7726042d6ef9281f1fae2b80953b3538e801a6836d7af790a","alternate":true}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-decl-a-eval-global-skip-early-err-for.js",{"sha256":"7ef5b1f369c167d6c92cb20514ab0f3b847c7b680348345ae6ff4928b4c9e1af","alternate":true}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-decl-a-eval-global-skip-early-err-switch.js",{"sha256":"c296dae4c2abbf408352a51055b7eb366a71b3869bfe582074e0462670e52705","alternate":true}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-decl-a-eval-global-skip-early-err-try.js",{"sha256":"a1f7274b77e4cec951a7e7fd5f44d0c98cd230ccc72fc5439529f7ed3c8def4d","alternate":true}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-decl-b-eval-global-skip-early-err-block.js",{"sha256":"11ecccdf8cda36858f66e143df10cf574f29cf2a91c23821be0a1c3be8d84b16","alternate":true}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-decl-b-eval-global-skip-early-err-for-in.js",{"sha256":"19e53fb3caa3ce522644538846541e1757949f7174e1b124f753c05c59a604bc","alternate":true}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-decl-b-eval-global-skip-early-err-for-of.js",{"sha256":"9ee5bbac7fed84c1ca643c3710344f9d7eba1bfbdb04226d488553c11b394a46","alternate":true}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-decl-b-eval-global-skip-early-err-for.js",{"sha256":"e81e335a154665156a790c452a78b9e7df1a31b9f5da84c7069ff2d501ed434f","alternate":true}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-decl-b-eval-global-skip-early-err-switch.js",{"sha256":"2cef3daac37a6acc01171f5164440ff06e1888bee431b5fbfe180b08d72e0034","alternate":true}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-decl-b-eval-global-skip-early-err-try.js",{"sha256":"a0f9c4ee383f0689407f8c04b733ae5fd69914cb126debe5475dab494f6669f5","alternate":true}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-stmt-eval-global-skip-early-err-block.js",{"sha256":"35d92ecb2eb87132cf33abcdf562b9064838d978e4e13b3b83b359603791e34b","alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-stmt-eval-global-skip-early-err-for-in.js",{"sha256":"ff45f6af3acd4a899c0d98b8d20298fc6b295dc89468d0b0769408f36a7f1793","alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-stmt-eval-global-skip-early-err-for-of.js",{"sha256":"50bebe0928dd140b585540a88416ce02d61b42e43b12e12849383dd368ed3b66","alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-stmt-eval-global-skip-early-err-for.js",{"sha256":"fa98f43e3e67a422b004b260dbee57a97ac36134e9d23231724936f420ceacd8","alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-stmt-eval-global-skip-early-err-switch.js",{"sha256":"c36f9b8164919f7304ada9bf3444bd23c5a0fd3bf420ea2059a74bdfce00297d","alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-stmt-eval-global-skip-early-err-try.js",{"sha256":"0d73e3053ac050a64e4d78ac4522a85bffe2877bef0a2f2158fbfc42bce338af","alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-decl-no-else-eval-global-skip-early-err-block.js",{"sha256":"3cc705f1a5ffe39bdc813871c36570ad6778bf469eea4e3f62ea583333ce732b","alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-decl-no-else-eval-global-skip-early-err-for-in.js",{"sha256":"419da62600e4e040e192a0e662cde9f5d2278e8bb593fd60793d448d0386f439","alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-decl-no-else-eval-global-skip-early-err-for-of.js",{"sha256":"9fb020b1fdae8b183cc9bc329e99351d553845bb549dba9e86e2e9346aba70b1","alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-decl-no-else-eval-global-skip-early-err-for.js",{"sha256":"8ff7844e9756380040b460c805840ec8708531a82542facf48bea5cd1c565adb","alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-decl-no-else-eval-global-skip-early-err-switch.js",{"sha256":"86377ffd1fb53e21c4342c4b80a423b4fe0aa23747f7a6216e200b0af6da30f0","alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-decl-no-else-eval-global-skip-early-err-try.js",{"sha256":"839c215b653edf6e393bcd1a7b8065fdc7e130cd4359676f0532e0d3b38e5397","alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-stmt-else-decl-eval-global-skip-early-err-block.js",{"sha256":"ad796d7feb036b28f52971ff7fb927b1f31dab66aecd2c63c5884c1ceee2acb9","alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-stmt-else-decl-eval-global-skip-early-err-for-in.js",{"sha256":"067f292acec9dc14d38ee133a574a36b690ad836a9c2bd96480fd754ab18a304","alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-stmt-else-decl-eval-global-skip-early-err-for-of.js",{"sha256":"d61472c0890cf2be72ac93275c4a2fd33faac32f2c9052c925cb2a4069d0b308","alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-stmt-else-decl-eval-global-skip-early-err-for.js",{"sha256":"1f3230145f58f79c6697cbb4f1b47765763fad99b9fdbdacdae69bfd9af10d8d","alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-stmt-else-decl-eval-global-skip-early-err-switch.js",{"sha256":"754942e45a9caa93ce6d28695096a9fd8c204bdb47c594c6cb5476980bfccb36","alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-stmt-else-decl-eval-global-skip-early-err-try.js",{"sha256":"18fb6ee08c34b3ef321e03caec92aa7635ae6289403443601e7899ae6403ea60","alternate":false}],
  ["test/annexB/language/eval-code/direct/global-switch-case-eval-global-skip-early-err-block.js",{"sha256":"c5630699f277993a41942eb6a29ac7ed45ac5b5b4acce560b57dbe5ab479df6d","alternate":false}],
  ["test/annexB/language/eval-code/direct/global-switch-case-eval-global-skip-early-err-for-in.js",{"sha256":"be307ef1c7438b5101e907c299d4e76f19b6ce2e97b710d67ec8baecb539753c","alternate":false}],
  ["test/annexB/language/eval-code/direct/global-switch-case-eval-global-skip-early-err-for-of.js",{"sha256":"690196b785b0709a28f07533b725052b8358a9be53dabdfc72d7b035a9d94fca","alternate":false}],
  ["test/annexB/language/eval-code/direct/global-switch-case-eval-global-skip-early-err-for.js",{"sha256":"6cb22d4bd21fca08f9b284e5386eb33f3cacef48c2907841d34449a9812e3772","alternate":false}],
  ["test/annexB/language/eval-code/direct/global-switch-case-eval-global-skip-early-err-switch.js",{"sha256":"a94e904e999ef0a6f29ad51d1a29134ca037b04b25f3cac0e8c9eb89ad5f627f","alternate":false}],
  ["test/annexB/language/eval-code/direct/global-switch-case-eval-global-skip-early-err-try.js",{"sha256":"9831bdaf0768a4d6e5cc9de627258004f56cfea1753238c7d9284831a66295eb","alternate":false}],
  ["test/annexB/language/eval-code/direct/global-switch-dflt-eval-global-skip-early-err-block.js",{"sha256":"682b0ba4197fe9acf1abb01f7f612dee850333ff2bd603f536cf535477aba88f","alternate":false}],
  ["test/annexB/language/eval-code/direct/global-switch-dflt-eval-global-skip-early-err-for-in.js",{"sha256":"ed02da9c63d092cde732059419d5c610ef63663188976b95d82ebd2987b9ed90","alternate":false}],
  ["test/annexB/language/eval-code/direct/global-switch-dflt-eval-global-skip-early-err-for-of.js",{"sha256":"e80654a39139cb041149c14a6d59765ff2fde32a8a9b86d610a313b8ece6939e","alternate":false}],
  ["test/annexB/language/eval-code/direct/global-switch-dflt-eval-global-skip-early-err-for.js",{"sha256":"95a213b0bd59b3350adeb0d952f68545278f41c1352e173030340da4e540746d","alternate":false}],
  ["test/annexB/language/eval-code/direct/global-switch-dflt-eval-global-skip-early-err-switch.js",{"sha256":"486e0b052882264022b7c0fce79fd2e4e1ac10fca609ce627b2e5cd0e1539d59","alternate":false}],
  ["test/annexB/language/eval-code/direct/global-switch-dflt-eval-global-skip-early-err-try.js",{"sha256":"664cf89b49b23621c6d9d561d22dd2a9a57d3331fc6dcc978b20cb98ca5193bd","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-block-decl-eval-global-skip-early-err-block.js",{"sha256":"c4bbeb80786858973228585b175354ca19db7ced2b7a6d4e9a766ee18f5b2fd9","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-block-decl-eval-global-skip-early-err-for-in.js",{"sha256":"c5e73eeca9a19c864dd076e33667c418ed592ffdab24e51c6f05b9ae4e589235","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-block-decl-eval-global-skip-early-err-for-of.js",{"sha256":"97b1a6db8c6d494d38de12d858780f4fd82e1a9ab8d842157b88a83c47b2307b","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-block-decl-eval-global-skip-early-err-for.js",{"sha256":"deab8e15ce548877450952e28712ec28ccffa8c0da32f98140ce7e11a68bc8f6","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-block-decl-eval-global-skip-early-err-switch.js",{"sha256":"201583e29dd93d34fcc17d7231e5f0bb8bc9029f8859b5e7623a3ba95a655897","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-block-decl-eval-global-skip-early-err-try.js",{"sha256":"80f2e88b2e70dd7f0c0ba9d8e1618853d4e852942201f94f1c736ce861d5e3ff","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-decl-a-eval-global-skip-early-err-block.js",{"sha256":"4e5b2c48e588df7cb96fba975bbd1343139c02f2aca9867adcaf9866f23ec242","alternate":true}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-decl-a-eval-global-skip-early-err-for-in.js",{"sha256":"920145a80ebd17bfa293edb84710241c089ac8e0f5ec69f2c88c82a1df426f6c","alternate":true}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-decl-a-eval-global-skip-early-err-for-of.js",{"sha256":"77147fc5dd07dd50764bc9728789d0107c6581bb174111ab822d74928c9418b9","alternate":true}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-decl-a-eval-global-skip-early-err-for.js",{"sha256":"143edbf3a2b37cfba9e7b4573fd3b35a8839a2e65a52cfd3aa61eb23dd15d84b","alternate":true}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-decl-a-eval-global-skip-early-err-switch.js",{"sha256":"03fb5dfaa9c7ef3d5eb0c3fd0bb88a5fe34138a1076cc74475e690bdf300fb5a","alternate":true}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-decl-a-eval-global-skip-early-err-try.js",{"sha256":"23bf3db8fb3a271c4d1d9ce22ca8f3b97ece433ffb1913561746fed9edf4fd92","alternate":true}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-decl-b-eval-global-skip-early-err-block.js",{"sha256":"ff706569159c93739fdaf9b3f34ca4653de594d1d85d3208ff22e2f8913c8986","alternate":true}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-decl-b-eval-global-skip-early-err-for-in.js",{"sha256":"87ffc6b6e3c9d1516b4543c4bf25ccc2d6e8aa82fa11045e9e27ff8c6ee0315e","alternate":true}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-decl-b-eval-global-skip-early-err-for-of.js",{"sha256":"7d03a6a10d5432e1771f6e8fcf9ad3220be4ece40829d658bceebcc5622b1e5f","alternate":true}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-decl-b-eval-global-skip-early-err-for.js",{"sha256":"12ce1988579c384826378357e130de5c119f26b9f46c162420602af8add99acf","alternate":true}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-decl-b-eval-global-skip-early-err-switch.js",{"sha256":"1326a9c5faeba5e0488ae2e1dbd4e0b83dc8e58dd3a850228dea8e51d44df3ff","alternate":true}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-decl-b-eval-global-skip-early-err-try.js",{"sha256":"8eed790300d61e00dc8e05717fbd91bd3ce83d1c2ffda849c188d7977a077b89","alternate":true}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-stmt-eval-global-skip-early-err-block.js",{"sha256":"97627425bfe2a7a3b34e35854aa42b9137e45a7c407408fdc7a22fe2be6aa336","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-stmt-eval-global-skip-early-err-for-in.js",{"sha256":"30b20167659c11e5264d09a9d32dc80141aaa83bf09cab9527a7fb9b54e12f8d","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-stmt-eval-global-skip-early-err-for-of.js",{"sha256":"e65d4017d5364b055db359d12b3f144fd0808a572644a5a97dbb8269fd90b20c","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-stmt-eval-global-skip-early-err-for.js",{"sha256":"956a01b7ece7e585b44c740187b2873b9023b38e75a0cf554d26ff32a52f0e1f","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-stmt-eval-global-skip-early-err-switch.js",{"sha256":"698c544b4a7843962d393c5a9539cc828667f72da456b669d40e7e36d7ff78c1","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-stmt-eval-global-skip-early-err-try.js",{"sha256":"c4cddc20a6fa7f2dd636e13ab61409073e7dda8170236f124aa90a5f4b210fc3","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-no-else-eval-global-skip-early-err-block.js",{"sha256":"a48f61f46157cccf0094fa709c4d633f3e3878c65264302fbd49ade71ef9d217","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-no-else-eval-global-skip-early-err-for-in.js",{"sha256":"284553bbb8e278a1b7a52cba26d9eaca244bd48125ede002efcf9cf102816233","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-no-else-eval-global-skip-early-err-for-of.js",{"sha256":"b3c8c838fd5b841be3c7e4f87b944685ed08fa2cdbbeef11ed96e20a38a6948f","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-no-else-eval-global-skip-early-err-for.js",{"sha256":"154d3a72dcad1ca7fcee0fbc511b46ac8625d25aec01ec534a0ae81a72471059","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-no-else-eval-global-skip-early-err-switch.js",{"sha256":"37ea9fb97ff53aa682c0456e44b7a6efc4a718c8e65ac0a4e23dcf47932d0dd7","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-no-else-eval-global-skip-early-err-try.js",{"sha256":"9ba91a460a1ee759feb7f5c92eb77923f7f9e81fd6da5d22c632a7893ffbb2a4","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-stmt-else-decl-eval-global-skip-early-err-block.js",{"sha256":"ca1dce370422cd57502360882441e811939336e0cd6811a2996ffbf7ee42dbd0","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-stmt-else-decl-eval-global-skip-early-err-for-in.js",{"sha256":"bc1d1279122b6af4c49da5798a8f6107a2244a0e9b9cec0400f0bca8ef9d478f","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-stmt-else-decl-eval-global-skip-early-err-for-of.js",{"sha256":"7b0a1c0fe2c9205362f15eb09bd6ff59f51316737a22a9a55ac4cb9ebc651472","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-stmt-else-decl-eval-global-skip-early-err-for.js",{"sha256":"77b85a5cf73d2120cebf72589f66ec26ab2e3bfe54bab9439689ee96d4041711","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-stmt-else-decl-eval-global-skip-early-err-switch.js",{"sha256":"09d1fc826054120b0af37e02bb28832c3af619d78d0b11178dfd6ad5420df752","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-stmt-else-decl-eval-global-skip-early-err-try.js",{"sha256":"9d90b2dbf4e31ca57b850e44319d65d7b2c35c002cd778c25308b91dc3841044","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-switch-case-eval-global-skip-early-err-block.js",{"sha256":"3883ea9cc6b086081d13a0c74f4ac064a59393665e3130755e5701a997e95c27","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-switch-case-eval-global-skip-early-err-for-in.js",{"sha256":"5005c1041a390a5714f9e3602527807c28a8a7bbfcc13ef8c84cb1fa1a6e8db8","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-switch-case-eval-global-skip-early-err-for-of.js",{"sha256":"71e10c50f76730c4fdff071c1e65379fd8f67d9beb3072e6c50d7c924d2dafcd","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-switch-case-eval-global-skip-early-err-for.js",{"sha256":"5bbf2fde1c1fec973b04f8d487f1b90816524d6b5fac9681d00eda41363da89d","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-switch-case-eval-global-skip-early-err-switch.js",{"sha256":"9c95f8b8e7b8b4e58f1ac41686cf4aa5382776796af808c1a9a68951300c2f27","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-switch-case-eval-global-skip-early-err-try.js",{"sha256":"49ed9b4385c4c07bca06a8429ff90ac738de6839742583bf2a2f6fae18a10186","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-switch-dflt-eval-global-skip-early-err-block.js",{"sha256":"5baaabe1f74597b058be48bad037cf3300d607c89cc2c11363a7a155a5c63aa5","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-switch-dflt-eval-global-skip-early-err-for-in.js",{"sha256":"cb7e6ccbdca47a90165e706b4298c641fb567eb5def5a910cad79cfd68313833","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-switch-dflt-eval-global-skip-early-err-for-of.js",{"sha256":"882d9346ba1d748fe1bce70b49915cb2988fc5a5d5def1ee017e30071c5f2b4e","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-switch-dflt-eval-global-skip-early-err-for.js",{"sha256":"ecb6ce50843f1faafe2da8aea4a2fe302f38e0c2450443ce435b0b9ad5449f5a","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-switch-dflt-eval-global-skip-early-err-switch.js",{"sha256":"79cb87e99d29ec1f00ea0c2416d471add77d91ad7dabc987da0223f05ec67747","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-switch-dflt-eval-global-skip-early-err-try.js",{"sha256":"edf62f0f6296d3ecd92ca0f0a06f13459cc3f079f85684db9413af4c3645784a","alternate":false}],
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
  return profile === "annexConflict" && spec !== undefined &&
    row.phase === "positive" && row.type === null && row.sha256 === spec.sha256 &&
    sameList(row.flags,["generated","noStrict"]) && sameList(row.includes,[]) &&
    sameList(row.modes,["sloppy"]) && sameList(row.harness,[...helpers.keys()]);
}

export function verifyEval(row,profile,harness) {
  if (profile !== "annexConflict") return false;
  assert.ok(permitsEval(row,profile),row.path);
  for (const [name,digest] of helpers) {
    const text = harness.get(name);
    assert.equal(typeof text,"string",name);
    assert.equal(hash(text),digest,name);
  }
  checked.add(row);
  return true;
}


export const observer = makeObserver(cases,(ctx,row,mode,spec) => {
  const {path} = row;
  assert.equal(mode,"sloppy",path);
  assert.ok(checked.has(row) && permitsEval(row,"annexConflict"),path);
  const err = ctx.ReferenceError, proto = err.prototype, evaluator = ctx.eval;
  const clean = noFailure(ctx,path);
  assert.equal("f" in ctx,false,path);
  assert.equal("_f" in ctx,false,path);
  let index = 0;
  const stages = ["prior to evaluation","following evaluation"];
  const errors = new Set();
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,self,args) {
      assert.ok(index === 0 || index === 2,path);
      const phase = stages[index/2];
      assert.equal(args.length,3,path);
      assert.equal(args[0],err,path);
      assert.equal(typeof args[1],"function",path);
      assert.equal(args[2],"An initialized binding is not created "+phase,path);
      assert.equal("f" in ctx,false,path);
      let calls = 0;
      const callback = new Proxy(args[1],{
        apply(cb,receiver,params) {
          assert.equal(++calls,1,path);
          assert.equal(params.length,0,path);
          try {
            return Reflect.apply(cb,receiver,params);
          } catch (e) {
            assert.equal(e.constructor,err,path);
            assert.equal(Object.getPrototypeOf(e),proto,path);
            assert.equal(errors.has(e),false,path);
            errors.add(e);
            throw e;
          }
        }
      });
      const result = Reflect.apply(fn,self,[err,callback,args[2]]);
      assert.equal(calls,1,path);
      assert.equal(errors.size,index/2+1,path);
      assert.equal(result,undefined,path);
      ++index;
      return result;
    }
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      assert.ok(index === 1 || index === 3,path);
      const phase = stages[(index-1)/2];
      assert.equal(args.length,3,path);
      assert.equal(args[0],"undefined",path);
      assert.equal(args[1],"undefined",path);
      assert.equal(args[2],"An uninitialized binding is not created "+phase,path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,undefined,path);
      ++index;
      return result;
    }
  });
  return result => {
    clean();
    assert.equal(index,4,path);
    assert.equal(errors.size,2,path);
    assert.equal(result,undefined,path);
    assert.equal(ctx.eval,evaluator,path);
    assert.equal("f" in ctx,false,path);
    assert.equal("_f" in ctx,spec.alternate,path);
    if (spec.alternate) {
      const d = Object.getOwnPropertyDescriptor(ctx,"_f");
      assert.ok(d && Object.hasOwn(d,"value"),path);
      assert.equal(d.value,undefined,path);
      assert.equal(d.writable,true,path);
      assert.equal(d.enumerable,true,path);
      assert.equal(d.configurable,true,path);
    }
  };
});
