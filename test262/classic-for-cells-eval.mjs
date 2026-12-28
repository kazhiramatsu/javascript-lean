import assert from "node:assert/strict";
import { Script } from "node:vm";

import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";

const cases = new Map([
  ["test/language/statements/for/scope-body-var-none.js",{"sha256":"f1e1b5089561ac4bad90677bee5735b1302ca93c0ebfb1e81eebc8dbfcd70297","kind":"body","probes":12}],
  ["test/language/statements/for/scope-head-var-none.js",{"sha256":"f980cdb9d3bc1ebdfc8cfa9c5dc8dd89e0534e8601377290c20b59ee4dc89fb1","kind":"head","probes":5}],
]);

export const observer = {
  paths: [...cases.keys()],
  get: path => cases.get(path),
  monitor: monitorClassicForCellsEval,
};

export function permitsEval(row) {
  return cases.has(row.path) && cases.get(row.path).sha256 === row.sha256;
}

const names = ["probeBefore","probeTest","probeBody","probeIncr"];
const messages = [
  "reference preceding statement",
  'reference from "test" position',
  "reference from statement body",
  'reference from "increment" position'
];

function expectedMessages(vector) {
  if (!vector) return [...messages,"reference following statement"];
  return messages.flatMap(m => [
    m+' (redeclared in "test" position)',
    m+" (redeclared in statement body)",
    m+' (redeclared in "increment" position)'
  ]);
}

function checkValue(actual,vector,expected,path) {
  if (!vector) return assert.equal(actual,expected[0],path);
  assert.ok(Array.isArray(actual),path);
  assert.equal(actual.length,3,path);
  for (let j=0; j<3; j++) assert.equal(actual[j],expected[j],path);
}

function finalState(ctx,vector,path) {
  assert.equal(ctx.x,2,path);
  assert.equal(ctx.run,false,path);
  assert.equal(ctx._,vector ? ctx.probeBody : undefined,path);
  for (const name of ["y","z"]) {
    assert.equal(Object.hasOwn(ctx,name),vector,path);
    assert.equal(ctx[name],vector ? 2 : undefined,path);
  }
  const callbacks = new Set();
  for (const name of names) {
    const f = ctx[name];
    assert.equal(typeof f,"function",path);
    assert.ok(!callbacks.has(f),path);
    callbacks.add(f);
    const first = f();
    const second = f();
    checkValue(first,vector,[2,2,2],path);
    checkValue(second,vector,[2,2,2],path);
    if (vector) assert.notEqual(first,second,path);
  }
}

function trace(source,row,vector) {
  const { path } = row;
  const ctx = scriptContext({ codeGeneration:{ strings:permitsEval(row),wasm:false } });
  new Script("const assert={sameValue(a,b){if(!Object.is(a,b))throw Error();}};")
    .runInContext(ctx,{timeout:1000});
  const order = vector
    ? ["probeBefore","run","x","probeTest","z","probeBody","_","run","y","probeIncr","x","y","z"]
    : ["probeBefore","run","x","_","probeTest","probeBody","run","probeIncr","x"];
  const snapshots = [
    [undefined,undefined,undefined], [1,undefined,undefined], [1,undefined,1], [1,1,1]
  ];
  const state = new Map();
  let seen = 0;
  for (const name of new Set(order)) Object.defineProperty(ctx,name,{
    configurable:true,enumerable:true,
    get() { return state.get(name); },
    set(value) {
      assert.equal(name,order[seen],path);
      if (names.includes(name)) {
        assert.equal(typeof value,"function",path);
        checkValue(value(),vector,snapshots[names.indexOf(name)],path);
      } else if (name === "_") {
        assert.equal(value,vector ? state.get("probeBody") : undefined,path);
      } else if (name === "run") {
        assert.equal(value,!state.has(name),path);
      } else {
        assert.equal(value,state.has(name) ? 2 : 1,path);
      }
      state.set(name,value);
      seen++;
    }
  });
  const result = new Script(source,{filename:path}).runInContext(ctx,{timeout:1000});
  assert.equal(result,undefined,path);
  assert.equal(seen,order.length,path);
  finalState(ctx,vector,path);
}

function monitorClassicForCellsEval(ctx,row,mode,spec,source) {
  const { path } = row;
  assert.equal(cases.get(path),spec,path);
  assert.ok(permitsEval(row),path);
  assert.equal(sha256(source),spec.sha256,path);
  assert.equal(mode,"sloppy",path);
  const vector = spec.kind === "body";
  const labels = expectedMessages(vector);
  assert.equal(labels.length,spec.probes,path);
  let seen = 0;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,receiver,args) {
      assert.ok(seen < spec.probes,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],2,path);
      assert.equal(args[1],2,path);
      assert.equal(args[2],labels[seen],path);
      const result = Reflect.apply(fn,receiver,args);
      assert.equal(result,undefined,path);
      seen++;
      return result;
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(seen,spec.probes,path);
    finalState(ctx,vector,path);
    for (const name of vector ? ["x","y","z","_"] : ["x","_"]) {
      const d = Object.getOwnPropertyDescriptor(ctx,name);
      assert.ok(d,path);
      assert.equal(d.writable,true,path);
      assert.equal(d.configurable,false,path);
    }
    trace(source,row,vector);
  };
}
