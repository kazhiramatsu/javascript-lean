import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";

// Fixed synthetic controls only. No source path or program input is accepted.
const controls = [
  ["sloppy","function entry(){ return leaf(); } entry();"],
  ["strict","function entry(){ 'use strict'; return leaf(); } entry();"],
  ["none","leaf();"],
  ["eval","eval(\"'use strict'; leaf()\");"],
  ["indirectEval","(0,eval)(\"'use strict'; leaf()\");"],
  ["declaration","function entry(){ 'use strict'; function f(){leaf()} f(); } entry();"],
  ["dynamic","var entry = Function(\"'use strict'; return leaf();\"); entry();"],
  ["constructor","function entry(){ 'use strict'; leaf(); } new entry();"],
  ["bound","var b = leaf.bind(null); function entry(){'use strict'; return b();} entry();"],
  ["sloppyEval","function f(){return leaf()} (function(){'use strict'; return eval('f();')})();"],
  ["sloppyDynamic","function f(){return leaf()} (function(){'use strict'; return new Function('return f();')()})();"],
  ["sloppyCall","function f(){return leaf()} (function(){'use strict'; return f.call(null)})();"],
  ["sloppyApply","function f(){return leaf()} (function(){'use strict'; return f.apply()})();"],
  ["sloppyBind","function f(){return leaf()} (function(){'use strict'; return f.bind(null)()})();"],
  ["getterStrict","var o={get value(){'use strict'; return leaf()}}; o.value;"],
  ["setterStrict","var o={set value(v){'use strict'; leaf()}}; o.value=1;"],
  ["getterLeaf","var o={get value(){var v=Object.getOwnPropertyDescriptor(o,'value').get; var c=v.caller; return c || v.caller.throwTypeError;}}; function entry(){'use strict'; return o.value} entry();"],
  ["strictLeaf","function entry(){'use strict'; return entry.caller} entry();"],
];
const boot = `
  var obs = [], own, inherited, state;
  function repr(x) {
    if (x === null) return 'null';
    if (x === undefined) return 'undefined';
    if (x === leaf) return 'leaf';
    if (typeof f === 'function' && x === f) return 'f';
    if (typeof entry === 'function' && x === entry) return 'entry';
    return typeof x === 'function' ? 'other-fn:' + x.name : typeof x;
  }
  function describe(x) {
    var d = Object.getOwnPropertyDescriptor(x,'caller');
    if (!d) return 'absent';
    return 'value' in d ? ['data',repr(d.value),d.writable,d.enumerable,d.configurable] :
      ['accessor',typeof d.get,typeof d.set,d.get===d.set,d.enumerable,d.configurable];
  }
  function leaf() {
    var first = leaf.caller;
    var desc = describe(leaf);
    var second = leaf.caller;
    obs.push([repr(first),repr(second),desc]);
    return first;
  }
  own = describe(leaf);
  inherited = describe(Function.prototype);
`;

export function callerCapabilities() {
  const observations = [];
  for (const [name,body] of controls) {
    const strings = ["eval","indirectEval","dynamic","sloppyEval","sloppyDynamic"].includes(name);
    const ctx = scriptContext({codeGeneration:{strings,wasm:false}});
    const run = code => new Script(code,{filename:"caller-control.js"}).runInContext(ctx,{timeout:1000});
    run(boot);
    let result;
    try {
      ctx.state = run(body);
      result = ["normal",run("repr(state)")];
    } catch (e) {
      if (Object.getPrototypeOf(e) !== ctx.TypeError.prototype) throw e;
      result = ["throw",e.name,e.message];
    }
    const extra = name === "getterLeaf" ? run("describe(Object.getOwnPropertyDescriptor(o,'value').get)") :
      run("typeof entry === 'function' ? describe(entry) : null");
    observations.push({name,own:ctx.own,inherited:ctx.inherited,after:run("describe(leaf)"),extra,
      obs:ctx.obs,result});
  }
  return observations;
}
