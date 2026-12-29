import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/parseFloat/S15.1.2.3_A2_T1.js",{"sha256":"a2e9da99e136314da8a7ef5057bc5be1720f27878c67c04ae68e74a2566d2cfe","kind":"space","probes":6,"profile":"numericGuards","guards":5,"same":1,"calls":11,"unit":9}],
  ["test/built-ins/parseFloat/S15.1.2.3_A2_T2.js",{"sha256":"4230bdb8f62aeb036a55c8879ac95ccb14866bc66c536770462d40609090f184","kind":"space","probes":6,"profile":"numericGuards","guards":5,"same":1,"calls":11,"unit":32}],
  ["test/built-ins/parseFloat/S15.1.2.3_A2_T3.js",{"sha256":"d3365830626f27e821918454b75643210ba8e9ced5316b1bbc8f0fbdb32fdf69","kind":"space","probes":3,"profile":"numericGuards","guards":2,"same":1,"calls":5,"unit":160}],
  ["test/built-ins/parseFloat/S15.1.2.3_A2_T4.js",{"sha256":"f3af0745e48c151f83ec9b15ea624f3501aa66ac8bab233640efb50a37f9ef44","kind":"space","probes":3,"profile":"numericGuards","guards":2,"same":1,"calls":5,"unit":12}],
  ["test/built-ins/parseFloat/S15.1.2.3_A2_T5.js",{"sha256":"addea47c11190250e3c908cde4fe19ba893b19da37028d3d953960ecbe5729ed","kind":"space","probes":3,"profile":"numericGuards","guards":2,"same":1,"calls":5,"unit":11}],
  ["test/built-ins/parseFloat/S15.1.2.3_A2_T6.js",{"sha256":"a4f3bc9839284a16e1c45bf07067a40e531fba10d2588f5c4cf8257248822cd7","kind":"space","probes":3,"profile":"numericGuards","guards":2,"same":1,"calls":5,"unit":13}],
  ["test/built-ins/parseFloat/S15.1.2.3_A2_T7.js",{"sha256":"99b97fd23e010a90ba81711e705ed1e2b43c756295d2ab2c622613eb742501c0","kind":"space","probes":3,"profile":"numericGuards","guards":2,"same":1,"calls":5,"unit":10}],
  ["test/built-ins/parseFloat/S15.1.2.3_A2_T8.js",{"sha256":"4b6161a088e62a5ae493ca950698abc5650d6ec1231b334e877a9b14e161eeff","kind":"space","probes":3,"profile":"numericGuards","guards":2,"same":1,"calls":5,"unit":8232}],
  ["test/built-ins/parseFloat/S15.1.2.3_A2_T9.js",{"sha256":"0a0fd6fc7e4039a978ae8e0cfcc03e9ccdbc22448a3afcd59488f44e5d9f0f93","kind":"space","probes":3,"profile":"numericGuards","guards":2,"same":1,"calls":5,"unit":8233}],
  ["test/built-ins/parseFloat/S15.1.2.3_A4_T1.js",{"sha256":"069c65ea18b1e47f349c039a119ea31d2481a894a7dbe8626e352ea24afff0a4","kind":"point","probes":9,"profile":"numericGuards","guards":9,"same":0,"calls":9}],
  ["test/built-ins/parseFloat/S15.1.2.3_A4_T2.js",{"sha256":"6f055e48f9fdb04cb86e8118fd5bf6f6557cdfcc5efeabf9ec8701f1eb8c212a","kind":"rollback","probes":5,"profile":"numericGuards","guards":5,"same":0,"calls":5}],
  ["test/built-ins/parseFloat/S15.1.2.3_A4_T3.js",{"sha256":"b88f7cfbb5080aea55e384330b51bec73aa14ec3269adcd83b075b26c47dd9c6","kind":"hex","probes":16,"profile":"numericGuards","guards":16,"same":0,"calls":16}],
  ["test/built-ins/parseFloat/S15.1.2.3_A4_T4.js",{"sha256":"0e81286d326fc15a1c649b6d350948b065dde213bc1c2d1bebe195bf6117c928","kind":"infinityTrail","probes":3,"profile":"numericGuards","guards":3,"same":0,"calls":3}],
  ["test/built-ins/parseFloat/S15.1.2.3_A4_T5.js",{"sha256":"094927eb6b566617383a39fed90a49d2dfb6e08e256f413a621f09743223507a","kind":"fraction","probes":10,"profile":"numericGuards","guards":10,"same":0,"calls":10,"garbage":true}],
  ["test/built-ins/parseFloat/S15.1.2.3_A4_T6.js",{"sha256":"33f2886656b2f1eb27ad4badf7ec0114422111d592f525cff70a358c892df6ae","kind":"leading","probes":3,"profile":"numericGuards","guards":3,"same":0,"calls":3,"garbage":true}],
  ["test/built-ins/parseFloat/S15.1.2.3_A4_T7.js",{"sha256":"6fe047f1c9c5276aced258fc62cc8690a6829d58d8d2005836bf6a6bbd817e8a","kind":"integer","probes":7,"profile":"numericGuards","guards":7,"same":0,"calls":7,"garbage":true}],
  ["test/built-ins/parseFloat/S15.1.2.3_A5_T1.js",{"sha256":"2c4413c3defd9f1f3c7dbc59720a6e67d7019de912a6fbdb1b381615a18e63ba","kind":"infinity","probes":3,"profile":"numericGuards","guards":3,"same":0,"calls":3}],
  ["test/built-ins/parseFloat/S15.1.2.3_A5_T2.js",{"sha256":"5b5ff2f0cb6ea9421c060c35976bd2fefe000781ca8fe48a122e6710842ef952","kind":"fraction","probes":10,"profile":"numericGuards","guards":10,"same":0,"calls":10,"garbage":false}],
  ["test/built-ins/parseFloat/S15.1.2.3_A5_T3.js",{"sha256":"c3756532c97477e3324e7a33658b350b1b10983502218f509c9ea59a40cc8c27","kind":"leading","probes":3,"profile":"numericGuards","guards":3,"same":0,"calls":3,"garbage":false}],
  ["test/built-ins/parseFloat/S15.1.2.3_A5_T4.js",{"sha256":"f2d878f5332c393ea18eb0a8c2ea5125e73d2b634b053af6f193fa9279201952","kind":"integer","probes":7,"profile":"numericGuards","guards":7,"same":0,"calls":7,"garbage":false}],
]);

const profile = "numericGuards";
const helpers = new Map(scripts);
const gate = pinned(cases,new Map([[profile,{includes:[],modes:["sloppy","strict"],flags:[]}]]),helpers);
export const { verifyEval, permitsEval } = gate;

function transcript({kind,garbage,unit}) {
  function suffix(pairs) {
    return pairs.map(([s,n])=>[s+(garbage ? "string" : ""),n]);
  }
  switch(kind) {
    case "space": {
      const ch=String.fromCharCode(unit);
      const positive=n=>[[ch.repeat(n)+"1.1",1.1],["1.1",1.1]];
      const negative=n=>[[ch.repeat(n)+"-1.1",-1.1],["-1.1",-1.1]];
      const rows=[...positive(1),...negative(2)];
      if(unit===9 || unit===32) {
        const k=unit===9 ? 3 : 7;
        rows.push(...positive(1),...positive(k),...negative(2*k+2));
      }
      return [...rows,[ch,NaN]];
    }
    case "point": return [["0x",0],["11x",11],["11s1",11],["11.s1",11],[".0s1",0],
      ["1.s1",1],["1..1",1],["0.1.1",0.1],["0. 1",0]];
    case "rollback": return [["1ex",1],["1e-x",1],["1e1x",10],["1e-1x",0.1],["0.1e-1x",0.01]];
    case "hex": return [..."0123456789ABCDEF"].map(c=>["0x"+c,0]);
    case "infinityTrail": return ["1","x","+1"].map(s=>["Infinity"+s,Infinity]);
    case "infinity": return [["Infinity",Infinity],["+Infinity",Infinity],["-Infinity",-Infinity]];
    case "fraction": return suffix([["-11.",-11],["01.",1],["+11.1",11.1],["01.1",1.1],
      ["-11.e-1",-1.1],["01.e1",10],["+11.22e-1",1.122],["01.01e1",10.1],["001.",1],["010.",10]]);
    case "leading": return suffix([["+.1",0.1],[".01",0.01],["+.22e-1",0.022]]);
    case "integer": return suffix([["-11",-11],["01",1],["-11e-1",-1.1],["01e1",10],
      ["001",1],["1e001",10],["010",10]]);
    default: assert.fail(kind);
  }
}

function capture(ctx,path,spec,instrument) {
  const rows=transcript(spec);
  assert.equal(rows.length,spec.calls,path);
  assert.equal(rows.length,(spec.same ? 2 : 1)*spec.guards+spec.same,path);
  let calls=0,checks=0;
  const watch=(holder,name,hooks)=>{
    const d=Object.getOwnPropertyDescriptor(holder,name);
    Object.defineProperty(holder,name,{...d,value:new Proxy(d.value,hooks)});
  };
  if(instrument) {
    watch(ctx,"Test262Error",{
      construct(){assert.fail("entered throw branch: "+path);},
      apply(){assert.fail("called throw helper: "+path);}
    });
    watch(ctx,"parseFloat",{apply(fn,self,args) {
      assert.ok(calls<rows.length,path);
      assert.equal(checks,0,path);
      const [s,n]=rows[calls++];
      assert.deepEqual([...args],[s],path);
      const result=Reflect.apply(fn,self,args);
      assert.equal(result,n,path);
      return result;
    }});
  }
  watch(ctx.assert,"sameValue",{apply(fn,self,args) {
    assert.equal(self,ctx.assert,path);
    assert.ok(checks++<spec.same,path);
    if(instrument) assert.equal(calls,rows.length,path);
    const expected=spec.unit===9 ? [NaN,NaN,"'\t'"] : [NaN,NaN];
    assert.deepEqual([...args],expected,path);
    return Reflect.apply(fn,self,args);
  }});
  return result=>{
    assert.equal(result,undefined,path);
    assert.equal(checks,spec.same,path);
    if(instrument) assert.equal(calls,spec.calls,path);
  };
}
function monitor(ctx,row,mode,spec,source) {
  const guard = gate;
  guard.requireSource(row,spec,source);
  const finish = capture(ctx,row.path,spec,false);
  return result => {
    finish(result);
    guard.trace(row,mode,spec,source,other => capture(other,row.path,spec,true));
  };
}

export const numericGuards = makeObserver(cases,monitor);
