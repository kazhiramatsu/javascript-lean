import assert from "node:assert/strict";

export const intlRoster=Object.freeze([
  "Collator","NumberFormat","DateTimeFormat","PluralRules","RelativeTimeFormat","ListFormat"
]);

// A fresh harnessed realm runs the original callback for every service.
// Optional services are supported in this profile. Synthetic replacement
// constructors, repeated callbacks and early exits do not count.
export function intlEach(ctx,script,path,begin) {
  const original=Object.getOwnPropertyDescriptor(ctx,"testWithIntlConstructors");
  assert.equal(typeof original?.value,"function",path);
  let groups=0, helpers=0;
  const monitored=new Proxy(original.value,{
    apply(run,receiver,args) {
      assert.equal(++helpers,1,path);
      assert.equal(args.length,1,path);
      const callback=new Proxy(args[0],{
        apply(fn,self,values) {
          const index=groups++, name=intlRoster[index];
          assert.ok(name,path);
          assert.equal(values.length,1,path);
          assert.equal(typeof values[0],"function",path);
          assert.equal(values[0],ctx.Intl[name],path);
          const check=begin(name,index,values[0]);
          const result=Reflect.apply(fn,self,values);
          assert.equal(result,undefined,path);
          check();
          return result;
        }
      });
      return Reflect.apply(run,receiver,[callback]);
    }
  });
  try {
    Object.defineProperty(ctx,"testWithIntlConstructors",{...original,value:monitored});
    assert.equal(script.runInContext(ctx,{timeout:2300}),undefined,path);
    assert.equal(helpers,1,path);
    assert.equal(groups,intlRoster.length,path);
  } finally {
    Object.defineProperty(ctx,"testWithIntlConstructors",original);
  }
}
