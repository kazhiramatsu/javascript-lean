import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";

const path="test/staging/sm/String/split-xregexp.js";
const digest="ed619de2714425b88ce69a9fdab0d0dcb3b0e89e5d28d6411eb6058543215f56";
const manifest="7a06760195f62aa6baf391e26f5d51c1cb57805e28fbe16851f21c77c7f7df95";

export function splitEvalMetadata(row,profile) {
  assert.equal(profile,"stringSplitEval",path);
  assert.equal(row.path,path);
  assert.equal(row.sha256,digest,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

// Reconstruct the ordered manifest from physical lines before enabling
// direct eval. Hash the source text, line numbers and each decoded string.
export function splitEvalInputs(row,profile,source) {
  splitEvalMetadata(row,profile);
  assert.equal(sha256(source),digest,path);
  const inputs=[];
  const lines=source.split("\n");
  for (const [index,line] of lines.entries()) {
    if (!/^    \["/.test(line)) continue;
    const m=/^    \[("(?:[^"\\]|\\.)*"),/.exec(line);
    assert.ok(m,path);
    const text=JSON.parse(m[1]);
    inputs.push({line:index+1,source:text,sha256:sha256(text)});
  }
  assert.deepEqual(lines.filter(x=>/\beval\b/.test(x)),["        var actual = eval(testCode[i][0]);"],path);
  assert.equal(inputs.length,56,path);
  assert.equal(new Set(inputs.map(x=>x.source)).size,56,path);
  assert.equal(sha256(JSON.stringify(inputs,null,2)+"\n"),manifest,path);
  return inputs;
}

// Keep the caller's eval binding and scope intact. The second run observes
// the intrinsic split result and the harness reads of its length and cells.
export function traceSplitEval(ctx,script,row,source) {
  const inputs=splitEvalInputs(row,"stringSplitEval",source);
  let calls=0, lengths=0, elements=0, next=0, current;
  const results=new Set(), proto=ctx.String.prototype;
  proto.split=new Proxy(proto.split,{
    apply(fn,self,args) {
      assert.equal(calls,lengths,path);
      assert.ok(calls<inputs.length,path);
      assert.equal(next,current?.length??0,path);
      assert.equal(ctx.testCode[calls][0],inputs[calls].source,path);
      current=Reflect.apply(fn,self,args);
      assert.ok(Array.isArray(current) && !results.has(current),path);
      results.add(current);
      next=0;
      ++calls;
      return current;
    },
  });
  ctx.assert.sameValue=new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      const [text,expected]=ctx.testCode[calls-1];
      assert.equal(text,inputs[calls-1].source,path);
      if (lengths<calls) {
        assert.deepEqual([...args],[current.length,expected.length],path);
        ++lengths;
      } else {
        assert.ok(next<current.length,path);
        assert.deepEqual([...args],[current[next],expected[next],text],path);
        ++next;
        ++elements;
      }
      return Reflect.apply(fn,self,args);
    },
  });
  assert.equal(script.runInContext(ctx,{timeout:1800}),undefined,path);
  assert.deepEqual([ctx.testCode.length,calls,lengths,elements],[56,56,56,153],path);
  assert.equal(next,current.length,path);
}
