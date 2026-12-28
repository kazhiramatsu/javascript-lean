import { readFileSync } from "node:fs";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import {execFileSync} from "node:child_process";
import {fileURLToPath} from "node:url";

if (process.env.TEST262_TEMPORAL_NODE && process.version !== "v26.15.1")
  console.log(execFileSync(process.env.TEST262_TEMPORAL_NODE,[fileURLToPath(import.meta.url)], {encoding:"utf8",env:{...process.env,TEST262_TEMPORAL_NODE:""}}));
const context=()=>scriptContext({codeGeneration:{strings:false,wasm:false}});
for(const file of ["Scope","Word","Class","Bad"]){
 const lean=readFileSync("tests/Test262RegExpFold"+file+".lean","utf8")
 for(const [,name,src,yes] of lean.matchAll(/theorem (\w+) : checked r#"([^]*?)"# = some (true|false) := by kernel_rfl/g)){
  const ctx=context(), values=[]
  ctx.assert=x=>values.push(x)
  new Script(src).runInContext(ctx,{timeout:1000})
  console.log("FOLD",process.version,name,yes,JSON.stringify(values))
 }
}
for(const pattern of ["(?i-:\\u212A)","(?i:\\u212A)","(?i-:k)","(?i:\\u017F)","(?i:\\u004B)","(?i:\\u006B)","\\u212A","(?i:\\u212A|k)"]){
 const rec=new Script('(["k","K","K","s","S","ſ"].map(ch=>new RegExp('+JSON.stringify(pattern)+',"u").test(ch)))').runInContext(context(),{timeout:1000})
 console.log("SCOPE",process.version,pattern,JSON.stringify(rec))
}
