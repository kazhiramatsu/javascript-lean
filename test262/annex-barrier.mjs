import assert from "node:assert/strict";
import { makeObserver, noFailure, bindings } from "./try-flow.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/annexB/language/function-code/block-decl-func-no-skip-try.js",{"sha256":"6a23262d38ff6daacc42e13d7b14d44a9e58dba8239bffd6b42151268dbcdb56","profile":"annexBarrier","kind":"simpleCatch","probes":3}],
  ["test/annexB/language/function-code/block-decl-func-skip-early-err-block.js",{"sha256":"523367a4d2104e5ee420c0d008bd3d2aec79d5abc1882057c9d2cdd2ca32459f","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/block-decl-func-skip-early-err-for-in.js",{"sha256":"a61dac6fd5288c38f16e8f4f808ff80f4492b368d4717ae4dde158274476ad61","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/block-decl-func-skip-early-err-for-of.js",{"sha256":"c433c867ce295a037ed523976e94ae11f59a33fcb8c3142360c5c560b4340698","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/block-decl-func-skip-early-err-for.js",{"sha256":"396c5267e384629e4552d22047c089e544838051136e3474673b31c84d1c5b99","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/block-decl-func-skip-early-err-switch.js",{"sha256":"63a36ccb4170886e4d03fce8af7d4fe132d74ffd5709393ece80b69b98c75af9","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/block-decl-func-skip-early-err-try.js",{"sha256":"161b1e86998c06a8fb6cff6e5872027d81b52045863c4d40186a6f5ccad6be21","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/if-decl-else-decl-a-func-no-skip-try.js",{"sha256":"8cc8add09fb581d79552626ba9bd207aaf0bf9719e59ddf58440acc0214338e2","profile":"annexBarrier","kind":"simpleCatch","probes":3}],
  ["test/annexB/language/function-code/if-decl-else-decl-a-func-skip-early-err-block.js",{"sha256":"c0193216cf28e5ff6ab31480228c8fb75e64cbd856be6dc310d79830e9bf99d3","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/if-decl-else-decl-a-func-skip-early-err-for-in.js",{"sha256":"e4b7f1d39ff89a4fcbd21569a14191628188ec9ab6a95871b69c68fad8d67d36","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/if-decl-else-decl-a-func-skip-early-err-for-of.js",{"sha256":"cc613aea2d65d8155af2630f227af8ddf73a65ebf03303a98f71b448a7d2153d","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/if-decl-else-decl-a-func-skip-early-err-for.js",{"sha256":"264421377f972a415dc844768f23746c143b93c52173ea389f70c8bd8b897bcd","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/if-decl-else-decl-a-func-skip-early-err-switch.js",{"sha256":"b8c4deda22b8f118c2ecf2c0228c9c58253254d63cec5891a343f4c8a4e74874","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/if-decl-else-decl-a-func-skip-early-err-try.js",{"sha256":"4d95e0b5c54a4b8921ffe4d9b57e4fe2debc05e9a16520e834f224c083237655","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/if-decl-else-decl-b-func-no-skip-try.js",{"sha256":"fbdcd66afecf5a66acdde3230ddab3729bbdf07adc69b29424e7ec92c2149342","profile":"annexBarrier","kind":"simpleCatch","probes":3}],
  ["test/annexB/language/function-code/if-decl-else-decl-b-func-skip-early-err-block.js",{"sha256":"9b24dd32d91bc274010c13b8441cb3a6c82e227824ea9997af79026485618682","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/if-decl-else-decl-b-func-skip-early-err-for-in.js",{"sha256":"6b353022e2eb4e00af05b26010d9aa86c802cf172c27aecd1fcad91606a7aaff","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/if-decl-else-decl-b-func-skip-early-err-for-of.js",{"sha256":"5c5cb1647bc2f6ce926b0ff7bec3b2cec7bae6d1d0ae930d66f06cb5ffffd20a","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/if-decl-else-decl-b-func-skip-early-err-for.js",{"sha256":"d1b87647083b3835df2ef159dc19625764a8e68b3683f58232054bcd0c46f783","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/if-decl-else-decl-b-func-skip-early-err-switch.js",{"sha256":"f43c8fad50cd39a7816056daca1763bba8e4fa8c8f0e28cafbe12b45b87d8813","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/if-decl-else-decl-b-func-skip-early-err-try.js",{"sha256":"da0e9874efa388a817cb76ebd6206083a08c540a03f3f75afc913f6fe6a97117","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/if-decl-else-stmt-func-no-skip-try.js",{"sha256":"6d5c2cf401e2b1d341789ee8d8b2312cec4f366240fd1318d9ba9b5b56e4c149","profile":"annexBarrier","kind":"simpleCatch","probes":3}],
  ["test/annexB/language/function-code/if-decl-else-stmt-func-skip-early-err-block.js",{"sha256":"6fabfcba21f062b94cf60f437a3c1f4eefa1ed369372e0c457c4c8885a9110ca","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/if-decl-else-stmt-func-skip-early-err-for-in.js",{"sha256":"54ba4212503f49913a7df457ac733a679b90799afc536f0e07bf1c0245a18862","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/if-decl-else-stmt-func-skip-early-err-for-of.js",{"sha256":"9699dabc6c3a96f6b8cebab62b2170b645ca94c4e5010fd26fb7576a073f1a47","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/if-decl-else-stmt-func-skip-early-err-for.js",{"sha256":"3b970df80c6497b94462c1afd4451f2bc00e0223991187a1497ecbfe908bbf3c","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/if-decl-else-stmt-func-skip-early-err-switch.js",{"sha256":"128b8a70fb8e7ca73515063c911f297e6f6a0a546d0df1ed0c8d872b90a063e7","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/if-decl-else-stmt-func-skip-early-err-try.js",{"sha256":"947fde17bf85f15796f2b25f7832a7b061f556228d433302c7bd61dc49032a63","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/if-decl-no-else-func-no-skip-try.js",{"sha256":"03b7dc2a7a549063e69e4c062e2567f4cd391a4aaee3d7db4ab310332576ed2d","profile":"annexBarrier","kind":"simpleCatch","probes":3}],
  ["test/annexB/language/function-code/if-decl-no-else-func-skip-early-err-block.js",{"sha256":"8efc6d97ad00c237715e7491e5f773f85f014397c69f0d5f39910c4f54653884","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/if-decl-no-else-func-skip-early-err-for-in.js",{"sha256":"c04e172fc39275c9419bc5c57dc6bf7c71b1031fc37300dac42e0ed986102cac","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/if-decl-no-else-func-skip-early-err-for-of.js",{"sha256":"cf5c649b112231c5f359b1a3b14898abe7fbbe8e2cc4d76632247081a0f40c19","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/if-decl-no-else-func-skip-early-err-for.js",{"sha256":"0d7cf71bbc634df9a226c714dec7f25b34f81571c7c0eaa52f1714b3a359cdb5","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/if-decl-no-else-func-skip-early-err-switch.js",{"sha256":"f7e4cb2a092c06ddc846a42dad509a18857615d62f36092441fc3f2b02ae4962","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/if-decl-no-else-func-skip-early-err-try.js",{"sha256":"b998ed0e8d4e0d12d207f32e651e6d9c3f5688753d8e0aa8727bb60250b49206","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/if-stmt-else-decl-func-no-skip-try.js",{"sha256":"34d97aa26cb1f2296e303ff566f14e350973ea0aa4d39560cb4605fe7f313076","profile":"annexBarrier","kind":"simpleCatch","probes":3}],
  ["test/annexB/language/function-code/if-stmt-else-decl-func-skip-early-err-block.js",{"sha256":"dbd76c80707d602c6d97c4c05f6136ef9457a07667c9cd9d9bca9af9e2e75023","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/if-stmt-else-decl-func-skip-early-err-for-in.js",{"sha256":"7f0ca3a2dd6e604c1dc64331e9d80938a06dbeeb36b7316fd1e9b1a54088952d","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/if-stmt-else-decl-func-skip-early-err-for-of.js",{"sha256":"9133e48d170f9e3462b4db8e39e5da48e50ab1c3fef102f77273290e462a31e3","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/if-stmt-else-decl-func-skip-early-err-for.js",{"sha256":"74319b0e4c2d45219ad0e953e722ca9151ddc00d41c223d375c0ffbfc617960c","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/if-stmt-else-decl-func-skip-early-err-switch.js",{"sha256":"262c1569c11ea0dca55a98009626ec10d7115374365eae4a8b93406b39890297","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/if-stmt-else-decl-func-skip-early-err-try.js",{"sha256":"20adad70a4ae6df4ab35ed243a89f19261746f7d762341c5ac0e5b6371e67301","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/switch-case-func-no-skip-try.js",{"sha256":"f124c27ee423cab87d41be9597c1fa97b225f7e4b811b82629d8b6d4072a74e8","profile":"annexBarrier","kind":"simpleCatch","probes":3}],
  ["test/annexB/language/function-code/switch-case-func-skip-early-err-block.js",{"sha256":"8d6bcc2ee5ce38bc58991cd351f82fc7dd580f860cf81c8a6e3b11a487f62f32","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/switch-case-func-skip-early-err-for-in.js",{"sha256":"349a3c5616fe48912935923ca8ec07fa58d3909140d2b85e91e2978c17c661f6","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/switch-case-func-skip-early-err-for-of.js",{"sha256":"7b20ab8e297a01064f8435b4fc72232aa87f463397a1d0575de888cdf102adb3","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/switch-case-func-skip-early-err-for.js",{"sha256":"88e58cba4590487c6c7934b332d8be1508fa75cde415b57f98a353d1efa7a153","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/switch-case-func-skip-early-err-switch.js",{"sha256":"5c8f4282fdf7d47ff6c5a97397085f2bf9162fe82081afc5eef9c6c610f6904b","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/switch-case-func-skip-early-err-try.js",{"sha256":"0ac08e46ed108990c9cf0217e6c51d2484240de5054a08912a72777bd11800fa","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/switch-dflt-func-no-skip-try.js",{"sha256":"75190dd99b0a2ba16f2489ae52e40e746bb9dd8433fd8f891481405bb4490412","profile":"annexBarrier","kind":"simpleCatch","probes":3}],
  ["test/annexB/language/function-code/switch-dflt-func-skip-early-err-block.js",{"sha256":"143d937c9beb83063f474432422b688421a99bf89ec8a8f917bf21227004d318","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/switch-dflt-func-skip-early-err-for-in.js",{"sha256":"102870f678601b2664ec9d6ec1b2d1d41f576fa427f9e7e4d3b88ae864521352","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/switch-dflt-func-skip-early-err-for-of.js",{"sha256":"bc4253c3ea5d2372d9a39e7e6a26122488581773afc58e751375936465cb67af","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/switch-dflt-func-skip-early-err-for.js",{"sha256":"cf32986a9a1306d78f81fa730e30205a865ae09e5a8976af703c01849917e61b","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/switch-dflt-func-skip-early-err-switch.js",{"sha256":"a66e8acda65a6bd705a19777ea4d31ffc4be00fb6c6e31d6884458cdd100d0b0","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/function-code/switch-dflt-func-skip-early-err-try.js",{"sha256":"02c04cc981d7ea12ec9e8f1d377833aa07245c44e85f0f386441e72a654ed888","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/block-decl-global-no-skip-try.js",{"sha256":"a1f4cb686e28ce0727b580e2a125621d76b3274ac765a34b8399586c2d6203cb","profile":"annexBarrier","kind":"simpleCatch","probes":3}],
  ["test/annexB/language/global-code/block-decl-global-skip-early-err-block.js",{"sha256":"e5dac85c956824696c527f78622cd7a0692971ad65ecdcdea17c58d88c1b67fc","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/block-decl-global-skip-early-err-for-in.js",{"sha256":"edb5a9279cc73d8a2f80d57f52d6b8c2cf7ff58fcb81360f3fba4c906b0a73f7","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/block-decl-global-skip-early-err-for-of.js",{"sha256":"f6eac2a76fc63844c2ab36c24e3e7de8e8bb5a4b8a43d18a19a423e6428a1d30","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/block-decl-global-skip-early-err-for.js",{"sha256":"dc065d46a17ffc6059ee9685410d448d17ea36781d1aa7e5217a6709885b5cf1","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/block-decl-global-skip-early-err-switch.js",{"sha256":"caf1fe584160ef3390db47eff85c5ee1269952108bfc8bf5c76f4a8524f8c5ac","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/block-decl-global-skip-early-err-try.js",{"sha256":"f61483048a21d455a8a61db11909776a9a6e85b0f6ed7b0e61b3d0efdf743e5f","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/if-decl-else-decl-a-global-no-skip-try.js",{"sha256":"01db0ec7c12a80a16697018b6d546e63604fd06e5cda82e14a529f4fa0fb290a","profile":"annexBarrier","kind":"simpleCatch","probes":3}],
  ["test/annexB/language/global-code/if-decl-else-decl-a-global-skip-early-err-block.js",{"sha256":"1a24ac601ed515d4425bee3d88a8748743686c6a4320598c3adbe2e88633ce44","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/if-decl-else-decl-a-global-skip-early-err-for-in.js",{"sha256":"2d17c5fe27f0a93d0cf52296235c47365584a1db92bc6f98b286c341d9b3e2b0","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/if-decl-else-decl-a-global-skip-early-err-for-of.js",{"sha256":"1056d4662eba5280563c245bbb47626ad085174a93c60c44ed20d28bb9004294","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/if-decl-else-decl-a-global-skip-early-err-for.js",{"sha256":"abf8fb33e25b52dce417eceb37b85b2a120cb629504c14c955d46cb68075e58f","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/if-decl-else-decl-a-global-skip-early-err-switch.js",{"sha256":"fa077e3ea94f2cadd87f55f0cade7a1c251486d0572badc3077c4e3b684fcfbc","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/if-decl-else-decl-a-global-skip-early-err-try.js",{"sha256":"b8a089b0a0de41a55e3fb3bc61154eed067480f609ed52ca666921001cfbe274","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/if-decl-else-decl-b-global-no-skip-try.js",{"sha256":"4c464139e330ddcef3726667c7e3489caa5bd95bd6d8133964f589df84496402","profile":"annexBarrier","kind":"simpleCatch","probes":3}],
  ["test/annexB/language/global-code/if-decl-else-decl-b-global-skip-early-err-block.js",{"sha256":"bbbb8fa6ec32ea42ae88dd5959e67d537b3ab691063b4fc51d53939b620f53e8","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/if-decl-else-decl-b-global-skip-early-err-for-in.js",{"sha256":"6bf59c5d0c8213593742e14e4b3012c7c5cea684aacb63ed69dda4bc714820f8","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/if-decl-else-decl-b-global-skip-early-err-for-of.js",{"sha256":"4a683c122e0da76a35cff29a6415f8b1bc4c37867f65bea415e40348288c4139","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/if-decl-else-decl-b-global-skip-early-err-for.js",{"sha256":"377c0280567138158955e4202906a275e2703678460564f17ad7f617325c341c","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/if-decl-else-decl-b-global-skip-early-err-switch.js",{"sha256":"e63688510ae2471c54dd0b67857471083b78fb17adb961db522f1dcc0415cab6","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/if-decl-else-decl-b-global-skip-early-err-try.js",{"sha256":"f31029c236c07c423581e3d0f39d5247ba82f69f1399517fa80cb07b25215d1c","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/if-decl-else-stmt-global-no-skip-try.js",{"sha256":"9c6eeb919aec38504bbb2bef33968d4c448bd3ae69e0cbba381947a894b1381e","profile":"annexBarrier","kind":"simpleCatch","probes":3}],
  ["test/annexB/language/global-code/if-decl-else-stmt-global-skip-early-err-block.js",{"sha256":"0c7634168f65dc1821c22a8e14c1d9b5dca6c78c56f9ef4d4ff6a280c2d57697","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/if-decl-else-stmt-global-skip-early-err-for-in.js",{"sha256":"d4eb1daf715efb2841e0a1ffce5990f8a305137f8edb3ba43b29f1b82db5f0fc","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/if-decl-else-stmt-global-skip-early-err-for-of.js",{"sha256":"ff4332ffd2604b4d243061c8af38505688221228165ded346e0b060db79151a1","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/if-decl-else-stmt-global-skip-early-err-for.js",{"sha256":"46f0e855a689dd37cbdf187cb56c073536b17fc25a7b08bbb0dbad2623c8e41c","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/if-decl-else-stmt-global-skip-early-err-switch.js",{"sha256":"2af729ba19bf02f9161c79f7465b763ab16e638b8fa299fd693fdc9f2f597009","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/if-decl-else-stmt-global-skip-early-err-try.js",{"sha256":"f6cf275853ec4c70bc595561df3d38151215fa7238b221a559f5434afe283b90","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/if-decl-no-else-global-no-skip-try.js",{"sha256":"12a1848d025811f169bc19820dae18b1bd07583dca93ab246e3d75f562ec9d37","profile":"annexBarrier","kind":"simpleCatch","probes":3}],
  ["test/annexB/language/global-code/if-decl-no-else-global-skip-early-err-block.js",{"sha256":"bfb8a4bf7d8aabe6c705f53942d816d0d429c1713e0f4c143083a5267a8cd7cf","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/if-decl-no-else-global-skip-early-err-for-in.js",{"sha256":"4b058a749ed7725247f4c03339d5b9937b248ff3711fc41cb7f1d1680d54111c","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/if-decl-no-else-global-skip-early-err-for-of.js",{"sha256":"54c74e5197a4264b9077ce5a70ea19e1c72781eecf34c54e92f89c5cda2abd23","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/if-decl-no-else-global-skip-early-err-for.js",{"sha256":"d9321531bf34c2f77676b53aa56dcc327af7c23fc514402bda1a56079d467f6d","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/if-decl-no-else-global-skip-early-err-switch.js",{"sha256":"95b274e3cd31515506ddd3b9cff53e462cdb953b1cf4375fc12b9faa8d871973","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/if-decl-no-else-global-skip-early-err-try.js",{"sha256":"8a843a2778271ac84f497d335415b66451ecfd2290091a76af82ed880c730303","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/if-stmt-else-decl-global-no-skip-try.js",{"sha256":"80298ee88f5f8eb2b54d0b04ee14cf9ae8c50ddee4fcd05ce796580d1f3a7ae6","profile":"annexBarrier","kind":"simpleCatch","probes":3}],
  ["test/annexB/language/global-code/if-stmt-else-decl-global-skip-early-err-block.js",{"sha256":"2088d12c4bcf50532540f9e9516129839f886bb64b5a13e27afb73bb25a42297","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/if-stmt-else-decl-global-skip-early-err-for-in.js",{"sha256":"3b12f5c1f8af040c7d084667c192d94a2a517ed729369757133bf81268309052","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/if-stmt-else-decl-global-skip-early-err-for-of.js",{"sha256":"f935f6333529bb67f4439252c152839b00c00065870768985bc0c9c5ac297582","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/if-stmt-else-decl-global-skip-early-err-for.js",{"sha256":"3f1b1bde94c56b4cf04e0d9d156697ff44435be631954ed9e04807440f7b05c5","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/if-stmt-else-decl-global-skip-early-err-switch.js",{"sha256":"9e6ead8d063c8360d4463ba775d6668b365386b7ed2c287de807f35b6b95cc0e","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/if-stmt-else-decl-global-skip-early-err-try.js",{"sha256":"fdba1a660f6bfd8f1447c6ee4f04f88d5b141470245f423a7c51b540859b7483","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/switch-case-global-no-skip-try.js",{"sha256":"e938c03c19ce24336e00b05b16f8939991f6e5e7dc3963932bcf936a3471984c","profile":"annexBarrier","kind":"simpleCatch","probes":3}],
  ["test/annexB/language/global-code/switch-case-global-skip-early-err-block.js",{"sha256":"a04847244680ef3b86f3edcf0734d66fff81ba7f344f80a41bee0ab83ded6c30","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/switch-case-global-skip-early-err-for-in.js",{"sha256":"70fe79bcc6e6a6b9388b3f66903c0642419bb4e4715aaa91ccd93ea7d7e0b403","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/switch-case-global-skip-early-err-for-of.js",{"sha256":"07857df7c3bcda44d9aead265ffaac2558c4440dd73d7902ffcd1fda92679aff","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/switch-case-global-skip-early-err-for.js",{"sha256":"44ee28edab7fe7a79b1eb9718aa95e76ad0fec8531233371570d10cac6a91e31","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/switch-case-global-skip-early-err-switch.js",{"sha256":"48b78409c4697a41409a4ed21148df622011a36a0b8c7947a77714a25706a670","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/switch-case-global-skip-early-err-try.js",{"sha256":"e22cb82a273a5bc0a7b677ca320329e56b6297c777d9989c4bc9b24a6be5a25e","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/switch-dflt-global-no-skip-try.js",{"sha256":"49000f72f8673db8d16833e566e32c0893024a2220f26fbf80d2a135e16de112","profile":"annexBarrier","kind":"simpleCatch","probes":3}],
  ["test/annexB/language/global-code/switch-dflt-global-skip-early-err-block.js",{"sha256":"0d1b27322002d83e26d17e3be355524a344e8f80df8d60d06e684578652e976b","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/switch-dflt-global-skip-early-err-for-in.js",{"sha256":"d95281ecde7ad9487f3a782147d1cafb249b677087663a957e9301e782bd9f53","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/switch-dflt-global-skip-early-err-for-of.js",{"sha256":"b7312efc464dcf3ddc30a3c928e00d6ada89a246ac9aafcf1416e55fd7ae7cb8","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/switch-dflt-global-skip-early-err-for.js",{"sha256":"f5ff9667b7ed177ecf357ea67ab28db8ee56f52dd10560646644456865cbcd05","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/switch-dflt-global-skip-early-err-switch.js",{"sha256":"5a33c09675a3a188c74809079ee4ef7f95c4cd0f33f95f1d36bfb0af607b4a39","profile":"annexBarrier","kind":"barrier","probes":4}],
  ["test/annexB/language/global-code/switch-dflt-global-skip-early-err-try.js",{"sha256":"2bb065eeabb7ac2b6ad42e609c4a6490438360648c4db1c810cb9b15da456927","profile":"annexBarrier","kind":"barrier","probes":4}],
]);

const profiles = new Map([["annexBarrier",{flags:["generated","noStrict"],modes:["sloppy"]}]]);
export const {verifyEval,requireSource} = pinned(cases,profiles);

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

function probes(ctx,path,spec) {
  const ref = ctx.ReferenceError;
  const intrinsics = ctx.assert;
  const rows = spec.kind === "simpleCatch" ? [
    ["sameValue",undefined,undefined,"Initialized binding created prior to evaluation"],
    ["sameValue","function","function","binding value is updated following evaluation"],
    ["sameValue",123,123]
  ] : ["prior to","following"].flatMap(when => [
    ["throws",ref,null,"An initialized binding is not created "+when+" evaluation"],
    ["sameValue","undefined","undefined","An uninitialized binding is not created "+when+" evaluation"]
  ]);
  assert.equal(rows.length,spec.probes,path);
  let seen = 0, thrown = 0;
  for (const method of ["throws","sameValue"]) {
    intrinsics[method] = new Proxy(intrinsics[method], {
      apply(fn,receiver,args) {
        assert.equal(receiver,intrinsics,path);
        assert.ok(seen < rows.length,path);
        const [expected,...values] = rows[seen++];
        assert.equal(expected,method,path);
        assert.equal(args.length,values.length,path);
        for (let i=0;i<args.length;i++) {
          if (method === "throws" && i === 1) continue;
          assert.equal(args[i],values[i],path);
        }
        if (method === "throws") {
          assert.equal(typeof args[1],"function",path);
          assert.equal(args[1].length,0,path);
          let called = false;
          args[1] = new Proxy(args[1],{
            apply(callback,self,params) {
              assert.equal(called,false,path);
              called = true;
              assert.equal(params.length,0,path);
              try { return Reflect.apply(callback,self,params); }
              catch (error) {
                assert.equal(Object.getPrototypeOf(error),ref.prototype,path);
                thrown++;
                throw error;
              }
            }
          });
        }
        const result = Reflect.apply(fn,receiver,args);
        assert.equal(result,undefined,path);
        return result;
      }
    });
  }
  return () => {
    assert.equal(seen,rows.length,path);
    assert.equal(thrown,spec.kind === "simpleCatch" ? 0 : 2,path);
  };
}

export const annexBarrier = makeObserver(cases,(ctx,row,mode,spec,source) => {
  const { path } = row;
  requireSource(row,spec,source);
  assert.equal(mode,"sloppy",path);
  for (const x of ["f","_f"]) assert.equal(x in ctx,false,path);
  const fnProto = ctx.Function.prototype;
  const objProto = ctx.Object.prototype;
  const clean = noFailure(ctx,path);
  const complete = probes(ctx,path,spec);
  return result => {
    clean();
    complete();
    assert.equal(result,undefined,path);
    const expected = new Map();
    if (path.includes("/global-code/")) {
      if (spec.kind === "simpleCatch") {
        ordinary(path,ctx.f,fnProto,objProto);
        expected.set("f",ctx.f);
      }
      if (path.includes("/if-decl-else-decl-")) expected.set("_f",undefined);
    }
    bindings(ctx,path,["f","_f"],expected);
  };
});
