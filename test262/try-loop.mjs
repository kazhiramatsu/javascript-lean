import assert from "node:assert/strict";
import { bindings, counters, instrument, makeObserver, noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/try/S12.14_A1.js",{"sha256":"f1bb6ab07ba4fd26d4faf90eb8fe4ecff1dde55be4866da08a96ade9139410ec","kind":"normal"}],
  ["test/language/statements/try/S12.14_A10_T1.js",{"sha256":"c939726b8fccdec130b6724201767a0cadcdca93d666db86524a001f32ece138","kind":"pre.throw"}],
  ["test/language/statements/try/S12.14_A10_T2.js",{"sha256":"e114c19e3fdf714c4a7d05758487d917f24022a9cc6cbabba16bf31eb15b5219","kind":"pre.continue"}],
  ["test/language/statements/try/S12.14_A10_T3.js",{"sha256":"0125c3f00b7c1e1bb763e55fde400dfb5ee1b43896e7652f89fbd911639f9f67","kind":"pre.break"}],
  ["test/language/statements/try/S12.14_A10_T4.js",{"sha256":"48878e99bd55814aaee18457d05cb7d28dd3179191d1afa6e4638ac5f4af013d","kind":"pre.override"}],
  ["test/language/statements/try/S12.14_A10_T5.js",{"sha256":"cf26c26fa0fd5ff145d231d53bef77e34cf71e3b156a69b206e4e19b765ac9aa","kind":"pre.alternate"}],
  ["test/language/statements/try/S12.14_A11_T1.js",{"sha256":"6a87d99d9fd9e5b0c04fdc2e78f835692b7b5a502250962cd1ad45ad01d9e68a","kind":"for.throw"}],
  ["test/language/statements/try/S12.14_A11_T2.js",{"sha256":"6a089f42168ae5fc376689a76c8d8183e30d170769bd6ad5e229f2c39d26e34b","kind":"for.continue"}],
  ["test/language/statements/try/S12.14_A11_T3.js",{"sha256":"91519eeee7aa059c7f1f0f012a36524ada4e018419b5b7607b2cabdc2e9ceaef","kind":"for.break"}],
  ["test/language/statements/try/S12.14_A11_T4.js",{"sha256":"9c66ac34ccfccc23f357f8cdba488b90dce042fa496317eb0fba25c68cf5ed2e","kind":"for.override"}],
  ["test/language/statements/try/S12.14_A2.js",{"sha256":"54d64b2518c2d87f1f8da0a95f3a583f469537449b1650631d9dd5ff741fe146","kind":"text"}],
  ["test/language/statements/try/S12.14_A3.js",{"sha256":"e8e648075a96119f8143a9d2cc0b35eed7c8690e3f1a6586e2a09545f6d2d89c","kind":"missing"}],
  ["test/language/statements/try/S12.14_A6.js",{"sha256":"0ab95c073bb40001c6a9c8b2afe6244be525c7f71c0ed7854b865e1a54f97037","kind":"scaling"}],
  ["test/language/statements/try/S12.14_A7_T1.js",{"sha256":"f1d904658f77f8da90814365fc617c98e8ca0d48034e09e035d5966fc32817b9","kind":"shadow"}],
  ["test/language/statements/try/S12.14_A7_T2.js",{"sha256":"978d1ed9ffbd0b164fb23f464a618414dcb26e2d6fc4235245b5d06b6e87c4da","kind":"replace"}],
  ["test/language/statements/try/S12.14_A7_T3.js",{"sha256":"0ba90a4ab5541ffa060300cc1d2d3a762a5928ed44372e4fed6d6472a5a3ccaf","kind":"nested"}],
  ["test/language/statements/try/S12.14_A8.js",{"sha256":"e8a8d71f763bd948a131d9b53b1c8796a6eae460fc498b5cf3ad139fb3360b81","kind":"condition"}],
  ["test/language/statements/try/S12.14_A9_T1.js",{"sha256":"9d077a94298192fc20c41ad814857777f2c940c0c5dfb17e21ff746a7c6dfa91","kind":"post.throw"}],
  ["test/language/statements/try/S12.14_A9_T2.js",{"sha256":"a765597549b996a8a7c4b2f3dfbc44d81647e4b1a0a49f1461495973854831e4","kind":"post.continue"}],
  ["test/language/statements/try/S12.14_A9_T3.js",{"sha256":"ed58a880e4dc113e5e6ce7e00a61899ee742fdd9a0f23b88d63be2fbb9ffdaf8","kind":"post.break"}],
  ["test/language/statements/try/S12.14_A9_T4.js",{"sha256":"f7306d36fda7b2a19e88137ff07b087f754703c9b91e159f0e071531889d2f35","kind":"post.override"}],
  ["test/language/statements/try/S12.14_A9_T5.js",{"sha256":"ee6ed285a0ecfb67982e931954a6d8d5e3d7ac13a5b5c2dbc7e42402b8a89cef","kind":"post.alternate"}],
  ["test/language/statements/try/optional-catch-binding-finally.js",{"sha256":"20395ba79dc0ec28315abcebe7dfcff3af36494810125cff6c91576419d086de","kind":"optional.final"}],
  ["test/language/statements/try/optional-catch-binding.js",{"sha256":"3a7cd1979d76b98edadc61aeccfea02555690647f1adb462285fe170b2377727","kind":"optional.catch"}],
]);

const names = ["i","c","c1","c2","c3","c4","c5","c6","c7","x","x1","x2","x3",
  "fin","fin2","fin3","fin4","fin5","fin6","fin7",
  "e","err","er1","er2","ex1","y","z","someValue"];

function pattern(kind) {
  const events = [], final = new Map();
  function set(key,v) {
    events.push(["set",key,v]);
    final.set(key,v);
  }
  function get(key) {
    assert.ok(final.has(key),key);
    const value = final.get(key);
    events.push(["get",key,value]);
    return value;
  }
  function add(key,n=1) { set(key,get(key)+n); }
  function twice(key) { set(key,2*get(key)); }
  function simple(key,v) { set(key,0); set(key,v); get(key); }
  function scaled(key) { set(key,0); set(key,2); twice(key); get(key); }

  function throwing(order) {
    set("i",0);
    if (order !== "post") get("i");
    for (let i=0;i<5;i++) {
      get("i");
      add("i");
      get("i");
    }
    get("i");
    get("i");
  }
  function alternating(order) {
    set("c",0); set("i",0); set("fin",0);
    if (order === "pre") get("i");
    for (let i=0;i<10;i++) {
      add("i");
      if (get("c") !== 0) { add("c",2); get("c"); }
      add("c",-1);
      add("fin");
      get("i");
    }
    get("fin");
  }
  function transfer(order,op,n) {
    const counted = order === "for";
    const stopping = op === "break";
    const flag = n === 1 || (counted && op === "continue" && n === 4) ? "fin" : "fin"+n;
    const flagPresent = n !== 5 && !(stopping && n === 6);
    // Only two of the for-continue bodies increment the header's i
    // themselves. The header still performs its own update.
    const self = counted && op === "continue" && (n === 1 || n === 4);
    const local = counted && stopping && n === 5;
    const key = self || local ? "i" : "c"+n;
    const index = counted && n <= (stopping ? 5 : 4) ? "i" : key;
    if (!self && !local) set(key,0);
    if (flagPresent) set(flag,0);
    if (counted) set(index,0);
    if (order !== "post") get(index);

    const repeats = stopping ? 1 : !counted ? 2 : self ? 3 : n <= 4 ? 5 : 10;
    for (let k=0;k<repeats;k++) {
      if (!(stopping && n === 5)) add(key);
      if (flagPresent) set(flag,1);
      if (stopping) break;
      if (index === "i") add(index);
      get(index);
    }
    if (flagPresent) get(flag);
    if (stopping || op === "override" || n >= 5 || (counted && !self)) get(key);
  }

  const [order,op] = kind.split(".");
  if (["pre","post","for"].includes(order)) {
    if (op === "throw") throwing(order);
    else if (op === "alternate") alternating(order);
    else {
      assert.ok(["continue","break","override"].includes(op));
      const entries = op === "override" ? 2 : op === "break" ? 7 : 6;
      for (let i=1;i<=entries;i++) transfer(order,op,i);
    }
  } else switch (kind) {
    case "normal":
      set("x",0);
      for (const n of [1,2]) {
        set("c"+n,0); set("x"+n,1); set("c"+n,1); get("x"+n); get("c"+n);
      }
      break;
    case "text":
    case "missing":
      simple("c2",1);
      set("c3",0);
      if (kind === "missing") set("x3",0);
      set("x3",1); set("c3",1); get("x3"); get("c3");
      break;
    case "scaling":
      set("c1",0); add("c1"); twice("c1"); get("c1");
      set("c2",0); add("c2"); twice("c2"); get("c2");
      set("c3",0); set("c3",1); twice("c3"); add("c3"); get("c3");
      set("c4",0); set("c4",1); add("c4"); get("c4");
      break;
    case "shadow":
    case "replace":
      simple("c4",1); simple("c5",1); simple("c6",1);
      set("c7",0); set("c7",1); add("c7"); get("c7");
      break;
    case "nested":
      simple("c2",1); simple("c3",1); scaled("c4"); simple("c5",1); scaled("c6");
      set("c7",0); set("c7",1); add("c7"); twice("c7"); get("c7");
      break;
    case "condition":
      set("c1",1); get("c1"); set("c2",1); get("c2");
      break;
    case "optional.final":
    case "optional.catch":
      break;
    default: assert.fail(kind);
  }
  return { final,events };
}

export const observer = makeObserver(cases,(ctx,row,mode,spec,source) => {
  const { path } = row;
  for (const name of names) assert.equal(name in ctx,false,path);
  const { final,events } = pattern(spec.kind);
  const passed = noFailure(ctx,path);
  return result => {
    assert.equal(result,undefined,path);
    passed();
    bindings(ctx,path,names,final);
    if (events.length) {
      instrument(row,mode,spec,source,extra => {
        const complete = counters(extra,path,final.keys(),events);
        return value => {
          assert.equal(value,undefined,path);
          complete();
        };
      });
    }
  };
});
