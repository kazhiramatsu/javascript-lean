import assert from "node:assert/strict";
import { Script } from "node:vm";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const observations = new Map([
  ["PlainDate/daysInWeek", [3,0]],
  ["PlainDateTime/daysInWeek", [3,0]],
  ["ZonedDateTime/daysInWeek", [3,0]],
  ["PlainDate/daysInMonth", [31,2]],
  ["PlainYearMonth/daysInMonth", [4,2]],
  ["PlainDateTime/daysInMonth", [18,7]],
  ["ZonedDateTime/daysInMonth", [18,4]],
]);

export function monthGridSite(path) {
  const hit = /^test\/built-ins\/Temporal\/(\w+)\/prototype\/(\w+)\/basic\.js$/.exec(path);
  if (!hit) return;
  const [,family,method] = hit;
  const plan = observations.get(family+"/"+method);
  if (plan) return {family,method,plan,features:["Temporal"],profile:"temporalMonthGrid"};
}

const globals = new Script("({T:Temporal,H:assert,A:Array.prototype})");

// Re-run after an unmodified execution. Distinguish normal exhaustion
// of the outer iterator from closing a destructuring iterator without
// asking it for another element.
export function observeMonthGrid({path},script,ctx) {
  const {family,method,plan:[count,width]} = monthGridSite(path);
  const {T,H,A} = globals.runInContext(ctx,{timeout:1000});
  const proto = T[family].prototype;
  const display = width === 4 ? T.PlainDateTime.prototype : proto;
  const seen = new Set();
  const rows = new Set();
  let table, current, closed = 0, exhausted = false, n = 0;
  let pending, rendered, projected, source, actual;
  wrap(A,Symbol.iterator,(fn,self,args)=>{
    assert.equal(args.length,0,path);
    assert.equal(Object.getPrototypeOf(self),A,path);
    const outer = !table;
    if (outer) table = self;
    else {
      assert.ok(width > 0,path);
      assert.equal(self,current,path);
    }
    assert.equal(self.length,outer ? count : width,path);
    const iter = Reflect.apply(fn,self,args);
    assert.equal(iter.return,undefined,path);
    let pos = 0;
    return {
      next() {
        const step = iter.next();
        if (outer) {
          assert.equal(n,pos,path);
          assert.equal(step.done,n === count,path);
          if (step.done) exhausted = true;
          else {
            assert.equal(step.value,table[n],path);
            current = step.value;
            rows.add(current);
          }
        } else {
          assert.equal(step.done,false,path);
          assert.equal(step.value,current[pos],path);
        }
        pos++;
        return step;
      },
      get return() {
        assert.ok(!outer && pos === width,path);
        closed++;
        return undefined;
      },
    };
  });
  if (width === 4) wrap(display,"toZonedDateTime",(fn,self,args)=>{
    assert.ok(!source && !projected,path);
    assert.equal(args.length,1,path);
    assert.equal(args[0],"UTC",path);
    assert.equal(Object.getPrototypeOf(self),display,path);
    source = self;
    projected = Reflect.apply(fn,self,args);
    assert.equal(projected.timeZoneId,"UTC",path);
    return projected;
  });
  const d = Object.getOwnPropertyDescriptor(proto,method);
  assert.equal(typeof d?.get,"function",path);
  assert.equal(d.set,undefined,path);
  assert.equal(d.enumerable,false,path);
  assert.equal(d.configurable,true,path);
  Object.defineProperty(proto,method,{...d,get:new Proxy(d.get,{apply(fn,self,args) {
    assert.ok(!pending && !seen.has(self),path);
    assert.equal(Object.getPrototypeOf(self),proto,path);
    assert.equal(Object.hasOwn(self,method),false,path);
    assert.equal(args.length,0,path);
    if (width) assert.equal(closed,n+1,path);
    if (!width) assert.equal(self,current,path);
    if (width === 2) assert.equal(self,current[0],path);
    if (width === 4) assert.equal(self,projected,path);
    pending = source ?? self;
    if (width > 2) {
      const fields = ["year","month","day","hour","minute","second"];
      for (let i=0;i<width-1;i++) assert.equal(pending[fields[i]],current[i],path);
    }
    seen.add(self);
    actual = Reflect.apply(fn,self,args);
    assert.equal(actual,width ? current[width-1] : 7,path);
    return actual;
  }})});
  wrap(display,"toString",(fn,self,args)=>{
    assert.equal(self,pending,path);
    assert.equal(args.length,0,path);
    assert.equal(rendered,undefined,path);
    rendered = Reflect.apply(fn,self,args);
    assert.equal(typeof rendered,"string",path);
    return rendered;
  });
  wrap(H,"sameValue",(fn,self,args)=>{
    assert.equal(self,H,path);
    assert.ok(pending && rendered,path);
    const msg = width ? actual+" days in the month of " : "Seven days in the week of ";
    // Read argument positions directly. Iterating this array would
    // re-enter our own hook in the test realm.
    assert.equal(args.length,3,path);
    assert.equal(args[0],actual,path);
    assert.equal(args[1],actual,path);
    assert.equal(args[2],msg+rendered,path);
    pending = rendered = source = projected = undefined;
    n++;
    return Reflect.apply(fn,self,args);
  });
  script.runInContext(ctx,{timeout:2000});
  assert.deepEqual([rows.size,seen.size,n,closed,exhausted,pending,source],
    [count,count,count,width ? count : 0,true,undefined,undefined],path);
}
