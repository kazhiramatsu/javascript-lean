import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/generators/iterator-next-non-object.js",{"sha256":"51fbf5f0be637f31b2279a65462614efe238e2ab60c4daf0cd54fdf5cc09c851","kind":"next","probes":78,"profile":"smNonObject"}],
  ["test/staging/sm/generators/yield-star-iterator-primitive.js",{"sha256":"5af671490b338dc020a01e4c9c4e3ca0d26d5d2c725f1b0d0450ce8afdef25ac","kind":"iterator","probes":6,"profile":"smNonObject"}],
]);

export const smNonObject=makeObserver(cases,(ctx,{path},_mode,{kind,probes})=>{
  const Type=ctx.TypeError;
  const symbol=ctx.Symbol.iterator;
  const values=[null,undefined,1,true,"a",symbol];
  const inputs=new Set(), iterators=new Set();
  let tests=0, thrown=0;
  ctx.assert.throws=new Proxy(ctx.assert.throws,{
    apply(fn,receiver,args) {
      assert.equal(args.length,2,path);
      assert.equal(args[0],Type,path);
      assert.equal(typeof args[1],"function",path);
      assert.ok(tests<probes,path);
      const seq=tests++;
      const action=new Proxy(args[1],{
        apply(cb,self,argv) {
          assert.equal(argv.length,0,path);
          try {
            return Reflect.apply(cb,self,argv);
          } catch(e) {
            assert.equal(Object.getPrototypeOf(e),Type.prototype,path);
            thrown++;
            throw e;
          }
        }
      });
      if(kind==="iterator") return Reflect.apply(fn,receiver,[Type,action]);
      const v=values[Math.floor(seq/13)];
      assert.equal(ctx.nonobj,v,path);
      const obj=ctx.iterable;
      inputs.add(obj);
      assert.equal(inputs.size,Math.floor(seq/13)+1,path);
      const original=obj[symbol];
      let calls=0;
      obj[symbol]=new Proxy(original,{
        apply(f,that,xs) {
          assert.equal(that,obj,path);
          assert.equal(xs.length,0,path);
          const it=Reflect.apply(f,that,xs);
          iterators.add(it);
          it.next=new Proxy(it.next,{
            apply(next,who,ns) {
              assert.equal(who,it,path);
              assert.equal(ns.length,seq%13===12?1:0,path);
              if(ns.length) assert.equal(ns[0],undefined,path);
              const result=Reflect.apply(next,who,ns);
              assert.equal(result,v,path);
              calls++;
              return result;
            }
          });
          return it;
        }
      });
      try {
        const out=Reflect.apply(fn,receiver,[Type,action]);
        assert.equal(iterators.size,seq+1,path);
        assert.equal(calls,1,path);
        return out;
      } finally {
        obj[symbol]=original;
      }
    }
  });
  return output=>{
    assert.equal(output,undefined,path);
    assert.equal(tests,probes,path);
    assert.equal(thrown,probes,path);
    if(kind==="next") {
      assert.equal(inputs.size,6,path);
      assert.deepEqual([...ctx.nonobjs],values,path);
    }
  };
});
