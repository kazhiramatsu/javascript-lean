import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";
import assert from "node:assert/strict";
import { bindings, counters, instrument, makeObserver, noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/if/S12.5_A1.1_T1.js",{"sha256":"a6a2a4a5dd754230c43491b12022c4e8f7bb8ca505813126f6c74f532439ac04","kind":"falsy","counter":null}],
  ["test/language/statements/if/S12.5_A1.1_T2.js",{"sha256":"52c7c351ffcf1b9981c8e106ebd8bf773a6c27dc3bd4406b2940dd3c82467e1f","kind":"falsyCount","counter":6}],
  ["test/language/statements/if/S12.5_A1.2_T1.js",{"sha256":"3b3f359477097463d9e385b2d42c8c4e83e59f9098a2a74ec178cc4f1ecfe19c","kind":"wrappers","counter":null}],
  ["test/language/statements/if/S12.5_A1.2_T2.js",{"sha256":"5ce964246f9a7bdea648a0a35d98a6c8188c081e1cfa15215f2ba00862a616f0","kind":"wrapperCount","counter":9}],
  ["test/language/statements/if/S12.5_A10_T1.js",{"sha256":"19b88e976ef67435a6c28e8e15b0521a7c8d5e14c9609942cf24e7c7b3a2e508","kind":"named","counter":null}],
  ["test/language/statements/if/S12.5_A10_T2.js",{"sha256":"d83a4b17fb48fef0f252f99c9283e57f7ae30809c8bb328ddbde7b032af35c70","kind":"namedCall","counter":null}],
  ["test/language/statements/if/S12.5_A12_T1.js",{"sha256":"1a3142caca1171c3073549948a17cb998334b94313ed50ec8a679c0afba64877","kind":"dangling","counter":null}],
  ["test/language/statements/if/S12.5_A12_T2.js",{"sha256":"35f21b1e1c4ab86751fe55683af85e4d88724ffd94644f791a032232e6a23771","kind":"blocked","counter":null}],
  ["test/language/statements/if/S12.5_A12_T3.js",{"sha256":"5ec48c73728faf786bbd0f172e6545be11b0b284be5afe655030522ddaa33f7a","kind":"nearest","counter":null}],
  ["test/language/statements/if/S12.5_A12_T4.js",{"sha256":"c89b291dd116c7bec98ea29a393e6f3adbd6d202130ac5fabe615df895be392f","kind":"assigned","counter":2}],
  ["test/language/statements/if/S12.5_A1_T1.js",{"sha256":"7b2620f9a76d9db5bc6d32955b4a0ea3ca49c89d639c6f1bb1f551b07d17e4ce","kind":"truthy","counter":null}],
  ["test/language/statements/if/S12.5_A1_T2.js",{"sha256":"d8098ce9d5e373736a56e5da70ffa4ef22f76025b93d4afabf57eb6388956e0e","kind":"truthyCount","counter":4}],
  ["test/language/statements/if/S12.5_A2.js",{"sha256":"e6de405072a409c00b7cf1e50ce69b84b219272c28897eef5d6b7abd66d0d9ec","kind":"eval","counter":null}],
  ["test/language/statements/if/S12.5_A3.js",{"sha256":"e27020881bbbec6895e0ea95899cd135668542794c4a1b660d133deeb230002f","kind":"abruptTest","counter":null}],
  ["test/language/statements/if/S12.5_A4.js",{"sha256":"f8b2de2499e4373aad863e99b2153111d3f8e48e0c2c68ccebb1038e3817bc6d","kind":"abruptArm","counter":null}],
  ["test/language/statements/if/S12.5_A5.js",{"sha256":"a057baccdc27179d90aad10a826f7e59d90cea107a2d29ada7f2bad559347564","kind":"scope","counter":null}],
  ["test/language/statements/if/empty-statement.js",{"sha256":"1b85b3cbfed66d359d5e0f200c5bf5bc0e7d1fce3c8c331cec91611a0ff4ae6f","kind":"empty","counter":null}],
]);


const dynamic = new Map([...cases].filter(([,s]) => s.kind === "eval"));
const ordinary = new Map([...cases].filter(([p]) => !dynamic.has(p)));

export function permitsEval(row) {
  return dynamic.has(row.path) && dynamic.get(row.path).sha256 === row.sha256 &&
    row.modes.length === 2 && row.modes.includes("sloppy") && row.modes.includes("strict");
}

function evalTrace(row,mode,spec,source) {
  const {path} = row;
  assert.ok(permitsEval(row),path);
  assert.equal(sha256(source),spec.sha256,path);
  const ctx = scriptContext({codeGeneration:{strings:true,wasm:false}});
  const intrinsic = ctx.eval;
  let reads = 0;
  // An accessor supplies the very same intrinsic. A proxy would make this indirect.
  Object.defineProperty(ctx,"eval",{get(){ ++reads; return intrinsic; }});
  const code = (mode === "strict" ? '"use strict";\n' : "") + source;
  const result = new Script(code,{filename:path}).runInContext(ctx,{timeout:1000});
  assert.equal(result,undefined,path);
  assert.equal(reads,1,path);
}

function boxes(ctx,path) {
  const plan = [
    ["Number",1,1],["Boolean",true,true],["String","1","1"],["String","A","A"],
    ["Boolean",false,false],["Number",NaN,NaN],["Number",null,0],
    ["String",undefined,"undefined"],["String","",""]
  ];
  const seen = new Set();
  for (const id of ["Number","Boolean","String"]) {
    ctx[id] = new Proxy(ctx[id],{
      construct(fn,args,target) {
        assert.ok(seen.size < plan.length,path);
        const [kind,x,y] = plan[seen.size];
        assert.equal(id,kind,path);
        assert.equal(args.length,1,path);
        assert.equal(args[0],x,path);
        const box = Reflect.construct(fn,args,target);
        assert.equal(Object.getPrototypeOf(box),fn.prototype,path);
        assert.equal(fn.prototype.valueOf.call(box),y,path);
        assert.ok(!seen.has(box),path);
        seen.add(box);
        return box;
      }
    });
  }
  return () => assert.equal(seen.size,plan.length,path);
}

function trace(ctx,path,spec) {
  const {kind,counter} = spec;
  const events = [];
  if (counter !== null) events.push(["set","c",0]);
  if (kind === "assigned") events.push(["set","c",2],["get","c",2]);
  else if (counter !== null) for (let i=0;i<counter;++i) {
    events.push(["get","c",i],["set","c",i+1],["get","c",i+1]);
  }
  const done = counters(ctx,path,counter === null ? [] : ["c"],events);
  const wrappers = ["wrappers","wrapperCount"].includes(kind) ? boxes(ctx,path) : () => {};
  let names = 0;
  if (kind === "scope") {
    Object.defineProperty(ctx,"__func",{
      get(){ ++names; throw new ctx.ReferenceError(); }
    });
  }
  if (kind === "abruptTest") {
    for (const name of ["abracadabra","blablachat"]) {
      Object.defineProperty(ctx,name,{get(){ ++names; return undefined; }});
    }
  }
  return output => {
    assert.equal(output,undefined,path);
    done();wrappers();
    assert.equal(names,kind === "scope" ? 2 : 0,path);
  };
}

function install(ctx,row,mode,spec,source) {
  const {path} = row;
  const clean = noFailure(ctx,path);
  return result => {
    assert.equal(result,undefined,path);
    clean();
    const slots = new Map();
    if (spec.counter !== null) slots.set("c",spec.counter);
    bindings(ctx,path,["c","e","__func","abracadabra","blablachat"],slots);
    if (spec.kind === "eval") evalTrace(row,mode,spec,source);
    else if (spec.counter !== null || ["wrappers","scope","abruptTest"].includes(spec.kind))
      instrument(row,mode,spec,source,other => trace(other,path,spec));
  };
}

export const observer = makeObserver(ordinary,install);
export const evalObserver = makeObserver(dynamic,install);
