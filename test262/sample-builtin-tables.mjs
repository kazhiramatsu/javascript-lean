import { constants, createContext } from "node:vm";

// A local inventory for a capability job. It does not evaluate any
// Test262 source, invoke constructors under test or load harness scripts.
export function sampleBuiltinTables(host = globalThis) {
  const ctx = createContext(constants.DONT_CONTEXTIFY, {
    microtaskMode: "afterEvaluate", codeGeneration: { strings: false, wasm: false }
  });
  const owners = [
    "Object", "Function", "Array", "String", "Boolean", "Number", "Date", "RegExp",
    "Error", "EvalError", "RangeError", "ReferenceError", "SyntaxError", "TypeError", "URIError"
  ];
  const tables = {};
  function visit(id, object) {
    const names = ctx.Object.getOwnPropertyNames(object);
    const rows = [];
    for (const name of names) {
      const d = ctx.Object.getOwnPropertyDescriptor(object,name);
      if (["constructor","arguments","caller"].includes(name)) {
        rows.push([name,"skip"]);
        continue;
      }
      const kind = "value" in d ? "data" : "accessor";
      try {
        const value = object[name];
        if (typeof value === "function") {
          rows.push([name,kind,"function",value.name,value.length,
            ctx.Object.hasOwn(value,"prototype"),"prototype" in value]);
        } else {
          rows.push([name,kind,typeof value]);
        }
      } catch (e) {
        rows.push([name,kind,"throw",e?.name]);
      }
    }
    tables[id] = rows;
  }
  for (const name of ["JSON","Math","Proxy"]) visit(name,ctx[name]);
  for (const name of owners) {
    visit(name,ctx[name]);
    visit(name+".prototype",ctx[name].prototype);
  }
  return { version: host.process?.version, tables };
}
