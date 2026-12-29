import assert from "node:assert/strict";
import { helpers } from "./async-atomic-agent-meta.mjs";
import { sha256 } from "./inventory.mjs";

const cases = new Map([
  ["test/built-ins/Atomics/waitAsync/bigint/false-for-timeout-agent.js",{"sha256":"ab4556f996887b375f82b73911a766dde667375b8db6a446b2437920baa283ec","profile":"asyncAtomicFast","kind":"flag64","probes":9,"child":"7e35534283e19093e63d12b4c9bfe9adf8a14897605aa2749c7e1e4a5c379398"}],
  ["test/built-ins/Atomics/waitAsync/bigint/negative-timeout-agent.js",{"sha256":"1e0ab56c8c3f3a8fc476f79377d1755a7065dafd84b45c3598c8c073effe6c2d","profile":"asyncAtomicFast","kind":"negative64","probes":4,"child":"85f881cad6560806fbf3e46663686b569c6923243f8a141dd9c8250e21320a0a"}],
  ["test/built-ins/Atomics/waitAsync/bigint/null-for-timeout-agent.js",{"sha256":"1e00b40950e89e19f63627ac197185367c00bd3652f33b451a4b4bae29a88525","profile":"asyncAtomicFast","kind":"null64","probes":9,"child":"ecaf0a4ed75693fef350a66a9a2f11bd847cbb385d469807ee887ebd103b2f93"}],
  ["test/built-ins/Atomics/waitAsync/bigint/object-for-timeout-agent.js",{"sha256":"face3f6412f3f021f693cc49a52e4dd127318899997d61cddeb940954a64798f","profile":"asyncAtomicFast","kind":"objects64","probes":9,"child":"78ced7f4ba52a7f9c755aaf74d57ceaa2f55a1b613e4404f7ea6ba17a1d1f30a"}],
  ["test/built-ins/Atomics/waitAsync/false-for-timeout-agent.js",{"sha256":"4ec1820c1fe7997706eb7370782ad6e8d8b1a379e6a9e0740882498ac02d2ffa","profile":"asyncAtomicFast","kind":"flag32","probes":9,"child":"0f33368d5eb4c94c552876d47c816637267cea8d144c1dd571119cca6a9879d0"}],
  ["test/built-ins/Atomics/waitAsync/negative-timeout-agent.js",{"sha256":"6b98b55f6c9a4f7f72c702d70a6dcf897f2749859d261b30d04c85abdce95628","profile":"asyncAtomicFast","kind":"negative32","probes":4,"child":"8da266df7f48d21eb02ef6014235889ca6ac528c86a6231d1c399bb9028c06fb"}],
  ["test/built-ins/Atomics/waitAsync/null-for-timeout-agent.js",{"sha256":"fe21414bb1420fae68fe661ca2493ce1d8a8ba3cd8d69bfa85258a803c7f9d36","profile":"asyncAtomicFast","kind":"null32","probes":9,"child":"adea10cb9f18da8ca463cd56a4c3b817822d844ee5ceff3b8da1c40af1ab99fa"}],
  ["test/built-ins/Atomics/waitAsync/object-for-timeout-agent.js",{"sha256":"02516c2948a2046106aa37276c84465f9c3bd43a21340878cd793d6841f77acd","profile":"asyncAtomicFast","kind":"objects32","probes":9,"child":"fb17f6bc862b7b8c827787692119cfea7c35354309a82227a2423e58107809cb"}],
  ["test/built-ins/Atomics/waitAsync/bigint/true-for-timeout-agent.js",{"sha256":"0739cde080a560087ccd72903080594af365ab3b8d2c87e6c4161eca6745acd5","profile":"asyncAtomicExpiry","kind":"truth64","probes":6,"child":"40f53c1495d77696d5da1f3cdd6c46e678f9aaa7d2a35edbc2c1dd45e95f8da0"}],
  ["test/built-ins/Atomics/waitAsync/true-for-timeout-agent.js",{"sha256":"c158f98f1287e63eeb097d0ca795e66b26d7473983b3d61be64527ae23890b41","profile":"asyncAtomicExpiry","kind":"truth32","probes":6,"child":"56933c5a9e0991f8bbaafc68d642de187dca761726d882c4009c660852076b01"}],
]);

export const asyncAtomicFastFor = path => cases.get(path)?.profile;

export function validateAsyncAtomicFast(row,profile) {
  const {path}=row, spec=cases.get(path);
  assert.ok(spec,path);
  assert.equal(profile,spec.profile,path);
  assert.equal(row.sha256,spec.sha256,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.includes,row.harness],
    ["positive",null,["async"],["sloppy","strict"],["atomicsHelper.js"],[...helpers.keys()]],path);
  return spec;
}

export function identifyChild(path,code) {
  const spec=cases.get(path);
  assert.ok(spec,path);
  assert.equal(typeof code,"string",path);
  assert.equal(sha256(code),spec.child,path);
  return spec;
}

export function authenticate({row,profile,source},harness) {
  const spec=validateAsyncAtomicFast(row,profile);
  assert.equal(typeof source,"string",row.path);
  assert.equal(sha256(source),spec.sha256,row.path);
  for (const [name,digest] of helpers) {
    const body=harness.get(name);
    assert.equal(typeof body,"string",name);
    assert.equal(sha256(body),digest,name);
  }
  return spec;
}

export function planFor(id) {
  const big=id.endsWith("64"),kind=id.slice(0,-2);
  assert.ok(["flag","null","objects","negative","truth"].includes(kind),id);
  assert.ok(big || id.endsWith("32"),id);
  const expiry=kind==="truth";
  const count=expiry ? 3 : kind==="negative" ? 1 : 6;
  return {kind,big,empty:false,stored:false,bytes:big ? 32 : 16,async:true,fast:true,expiry,
    reports:Array(count).fill("timed-out"),paused:count===1 ? 1 : 3,
    one:big ? 1n : 1,zero:big ? 0n : 0};
}
