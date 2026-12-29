import assert from "node:assert/strict";
import vm from "node:vm";

// null denotes the primitive undefined and "empty" the missing completion.
// A present undefined must overwrite the strict directive's earlier value.
const prefix = "test/language/asi/";
const entries = [
  ["S7.9.2_A1_T2.js",3,{}],
  ["S7.9.2_A1_T5.js",null,{"a":2,"b":2,"c":4}],
  ["S7.9_A1.js",null,{"i":2,"j":2,"result":true}],
  ["S7.9_A10_T10.js",3,{}],
  ["S7.9_A10_T11.js",3,{}],
  ["S7.9_A10_T12.js",3,{}],
  ["S7.9_A10_T7.js",2,{}],
  ["S7.9_A10_T9.js",3,{}],
  ["S7.9_A11_T1.js",null,{"x":0}],
  ["S7.9_A11_T10.js",null,{"x":-1}],
  ["S7.9_A11_T11.js",null,{"x":-1}],
  ["S7.9_A11_T2.js",null,{"x":0}],
  ["S7.9_A11_T3.js",null,{"x":1}],
  ["S7.9_A11_T5.js",null,{"x":-1}],
  ["S7.9_A11_T6.js",null,{"x":-1}],
  ["S7.9_A11_T7.js",null,{"x":-1}],
  ["S7.9_A11_T9.js",null,{"x":-1}],
  ["S7.9_A2.js",null,{"i":1,"j":0,"result":true}],
  ["S7.9_A5.2_T1.js",null,{"x":0,"y":1}],
  ["S7.9_A5.4_T1.js",null,{"x":1,"y":0}],
  ["S7.9_A5.6_T1.js",null,{"x":0,"y":2}],
  ["S7.9_A5.6_T2.js",null,{"x":0,"y":0}],
  ["S7.9_A5.8_T1.js",null,{"x":0,"y":3,"z":3}],
  ["S7.9_A5.9_T1.js",null,{"x":1,"y":1,"z":2}],
  ["S7.9_A6.1_T1.js",null,{}],
  ["S7.9_A6.1_T10.js",null,{}],
  ["S7.9_A6.1_T11.js",null,{}],
  ["S7.9_A6.1_T12.js",null,{}],
  ["S7.9_A6.1_T13.js",null,{}],
  ["S7.9_A6.1_T2.js",null,{}],
  ["S7.9_A6.1_T3.js",null,{}],
  ["S7.9_A6.1_T4.js",null,{}],
  ["S7.9_A6.1_T5.js",null,{}],
  ["S7.9_A6.1_T6.js",null,{}],
  ["S7.9_A6.1_T7.js",null,{}],
  ["S7.9_A6.1_T8.js",null,{}],
  ["S7.9_A6.1_T9.js",null,{}],
  ["S7.9_A7_T1.js","empty",{"x":1}],
  ["S7.9_A7_T2.js","empty",{"x":1}],
  ["S7.9_A7_T3.js",1,{"x":1}],
  ["S7.9_A7_T4.js","empty",{"x":null}],
  ["S7.9_A7_T5.js","empty",{"x":1}],
  ["S7.9_A7_T6.js","empty",{"x":null,"y":null}],
  ["S7.9_A7_T7.js",null,{}],
  ["S7.9_A7_T8.js","empty",{"x":null,"y":null}],
  ["S7.9_A7_T9.js","empty",{"x":null,"y":1}],
  ["S7.9_A8_T1.js","empty",{}],
  ["S7.9_A8_T2.js","empty",{}],
  ["S7.9_A8_T3.js","empty",{}],
  ["S7.9_A8_T4.js",1,{}],
  ["S7.9_A8_T5.js",1,{}],
  ["S7.9_A9_T1.js",null,{}],
  ["S7.9_A9_T2.js",true,{}],
  ["S7.9_A9_T5.js",null,{}],
  ["S7.9_A9_T9.js",null,{}],
  ["do-while-same-line.js",null,{"x":39}],
];
// Global bindings are in declaration order. The call count is an
// additional Lean obligation, without instrumentation in the engine.
const calls = [
  ["S7.9.2_A1_T4.js",null,{a:1,b:2,test:"function",x:null},1],
  ["S7.9.2_A1_T7.js",null,{c:"function",a:20,b:2,d:4,e:5},1],
  ["S7.9_A10_T1.js",NaN,{},0],
  ["S7.9_A10_T3.js",NaN,{},0],
  ["S7.9_A10_T5.js",NaN,{},0],
  ["S7.9_A3.js",null,{f1:"function",f2:"function"},2],
  ["S7.9_A5.5_T1.js",null,{f:"function",x:6},1],
  ["S7.9_A5.5_T2.js",null,{result:"function"},0],
  ["S7.9_A5.5_T3.js",null,{result:1},1],
  ["S7.9_A5.5_T4.js",null,{x:6},1],
  ["S7.9_A5.5_T5.js",null,{x:7},2],
];
const cases = new Map([
  ...entries.map(([file,value,vars]) => [prefix+file,{value,vars,profile:"asiFlow"}]),
  ...calls.map(([file,value,vars,count]) => [prefix+file,{value,vars,count,profile:"asiCall"}]),
]);
assert.equal(cases.size,entries.length+calls.length);

export const asiProfile = path => cases.get(path)?.profile;

export function asiMetadata(row,profile) {
  const {path} = row;
  assert.ok(cases.has(path),path);
  assert.equal(profile,asiProfile(path),path);
  assert.deepEqual([row.features,row.includes,row.flags,row.modes,row.harness,row.phase,row.type],
    [[],[],[],["sloppy","strict"],["assert.js","sta.js"],"positive",null],path);
}

function datum(value) {
  if (Number.isNaN(value)) return ".number .nan";
  if (value === null) return ".undef";
  if (typeof value === "boolean") return ".flag "+value;
  assert.ok(Number.isSafeInteger(value) && !Object.is(value,-0));
  const n = "(Number.ofNat "+Math.abs(value)+")";
  return ".number "+n+(value < 0 ? ".negate" : "");
}

export function asiReport(path) {
  const {value,vars,profile,count} = cases.get(path);
  const expected = value === "empty" ? "none" : "some ("+datum(value)+")";
  const bindings = Object.entries(vars).map(([name,x]) => {
    assert.match(name,/^[a-z][a-z0-9]*$/);
    const want = profile === "asiFlow" ? datum(x) :
      x === "function" ? ".function" : ".primitive ("+datum(x)+")";
    return "("+JSON.stringify(name)+","+want+")";
  });
  if (profile === "asiCall") {
    assert.ok(Number.isSafeInteger(count) && count >= 0);
    return "⟨"+datum(value)+",["+bindings.join(",")+"],"+count+"⟩";
  }
  return "⟨"+expected+",["+bindings.join(",")+"]⟩";
}

export function observeAsi(row,ctx,result,mode) {
  const {path} = row, {value,vars} = cases.get(path);
  const expected = value === "empty" ? (mode === "strict" ? "use strict" : undefined) : value ?? undefined;
  assert.equal(result,expected,path);
  const global = vm.runInContext("globalThis",ctx,{timeout:1000});
  for (const [name,want] of Object.entries(vars)) {
    const desc = Object.getOwnPropertyDescriptor(global,name);
    assert.ok(desc && Object.hasOwn(desc,"value"),path+" "+name);
    if (want === "function") assert.equal(typeof desc.value,"function",path+" "+name);
    else assert.equal(desc.value,want ?? undefined,path+" "+name);
  }
}
