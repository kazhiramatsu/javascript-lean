import assert from "node:assert/strict";
import { Script } from "node:vm";

// Monitor only a fresh second realm. The uninstrumented child run, the
// helper digests, the exact source and the flag are checked separately.
function trace(ctx,path) {
  const proto=new Script("Object.getPrototypeOf((function*(){}).prototype)")
    .runInContext(ctx,{timeout:1000});
  const active=[], calls=[], collections=[], restore=[];
  function intercept(target,key,handler) {
    const original=target[key];
    target[key]=new Proxy(original,{apply:handler});
    restore.push(()=>{target[key]=original;});
  }
  for(const name of ["next","throw"]) intercept(proto,name,(fn,self,args)=>{
    const event={name,self,args:[...args],inner:[],gc:0};
    (active.at(-1)?.inner??calls).push(event);
    active.push(event);
    try {
      event.result=Reflect.apply(fn,self,args);
      return event.result;
    } catch(error) {
      event.error=error;
      throw error;
    } finally {
      active.pop();
    }
  });
  let comparisons=0;
  intercept(ctx.assert,"sameValue",(fn,self,args)=>{
    const out=Reflect.apply(fn,self,args);
    assert.equal(out,undefined,path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],args[1],path);
    comparisons++;
    return out;
  });
  intercept(ctx,"assertIteratorResult",(fn,self,args)=>{
    const entry=calls.at(-1), check=comparisons;
    const out=Reflect.apply(fn,self,args);
    assert.equal(out,undefined,path);
    assert.equal(args.length,3,path);
    assert.equal(entry.result,args[0],path);
    assert.equal(entry.check,undefined,path);
    assert.equal(comparisons,check+2,path);
    entry.check={value:args[1],done:args[2]};
    return out;
  });
  intercept(ctx.assert,"throws",(fn,self,args)=>{
    const n=calls.length;
    const out=Reflect.apply(fn,self,args);
    assert.equal(out,undefined,path);
    assert.equal(args.length,2,path);
    assert.equal(calls.length,n+1,path);
    const entry=calls[n];
    assert.equal(entry.check,undefined,path);
    assert.equal(entry.error.constructor,args[0],path);
    entry.check={error:args[0]};
    return out;
  });
  return {
    calls,collections,
    before(i) {
      assert.equal(i,collections.length,path);
      assert.ok(active.length===1 || active.length===2,path);
      active.at(-1).gc++;
      collections.push(calls.length-1);
    },
    detach() {
      for(const undo of restore) undo();
      assert.equal(comparisons,calls.filter(e=>e.result!==undefined).length*2,path);
      assert.equal(active.length,0,path);
    }
  };
}

const end={kind:"next",done:true,value:undefined};
const signal=Object.freeze({});
const abort={kind:"throw",caught:1,inject:1};
const override={kind:"throw",caught:2,inject:2};
const sent=(inject,value)=>({kind:"throw",done:false,inject,value});
const pending=caught=>({kind:"next",caught});
const next=value=>({kind:"next",value,done:false});
const values=(...xs)=>[...xs.map(next),end,end];

function expect(ctx,path,events) {
  const {calls,collections}=events;
  let position=0;
  const iterators=new Set(),objects=new Set(),signals=new Set(),checkedGc=[];
  function record(o,v,done) {
    assert.equal(Object.getPrototypeOf(o),ctx.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(o),["value","done"],path);
    assert.equal(o.value,v,path);
    assert.equal(o.done,done,path);
    assert.ok(!objects.has(o),path);
    objects.add(o);
  }
  function setup(o) {
    assert.ok(!iterators.has(o),path);
    iterators.add(o);
    return o;
  }
  function history(delegated,requests) {
    let self,inner,closed=false;
    const errors=new Map();
    for(const [i,q] of requests.entries()) {
      const n=position++, event=calls[n];
      assert.ok(event,path);
      if(i===0) self=setup(event.self);
      assert.equal(event.self,self,path);
      assert.equal(event.name,q.kind,path);
      if(q.inject) {
        assert.equal(event.args.length,1,path);
        const e=event.args[0];
        assert.equal(e.constructor.name,q.inject===1?"Sentinel":"Sentinel2",path);
        assert.equal(Object.getPrototypeOf(e),e.constructor.prototype,path);
        assert.ok(!signals.has(e),path);
        signals.add(e);
        errors.set(q.inject,e);
      } else {
        assert.deepEqual(event.args,q.send?["foo"]:[],path);
      }
      const exception=q.caught?errors.get(q.caught):undefined;
      const wanted=q.value===signal?event.args[0]:q.value;
      if(q.caught) {
        assert.ok(exception,path);
        assert.equal(event.error,exception,path);
        assert.equal(event.check.error,exception.constructor,path);
        assert.equal(event.result,undefined,path);
      } else {
        assert.equal(event.error,undefined,path);
        record(event.result,wanted,q.done);
        assert.equal(event.check.value,wanted,path);
        assert.equal(event.check.done,q.done,path);
      }
      const crosses=delegated && !closed && (i!==0 || q.kind==="next");
      assert.equal(event.inner.length,crosses?1:0,path);
      let leaf=event;
      if(crosses) {
        leaf=event.inner[0];
        if(i===0) inner=setup(leaf.self);
        assert.equal(leaf.self,inner,path);
        assert.equal(leaf.name,q.kind,path);
        assert.equal(leaf.args.length,1,path);
        assert.equal(leaf.args[0],i===0?undefined:event.args[0],path);
        assert.equal(leaf.inner.length,0,path);
        assert.equal(leaf.error,event.error,path);
        assert.equal(event.gc,0,path);
        // A yield is forwarded by identity. The outer generator creates
        // its own terminal result after reading the inner value.
        if(q.done) record(leaf.result,wanted,true);
        else assert.equal(leaf.result,event.result,path);
      }
      assert.equal(leaf.gc,q.gc?1:0,path);
      if(q.gc) checkedGc.push(n);
      if(q.done || q.caught) closed=true;
    }
    assert.ok(closed,path);
  }
  function suite(ordinary,plain,sentValues=plain) {
    const resp=(xs,send)=>xs.map((value,i)=>({
      kind:"next",send,done:i===xs.length-1,value,gc:value==="qux"
    }));
    const seq=resp(plain,false);
    for(const via of (ordinary?[false,true]:[false,true,false])) {
      history(via,[...seq,end]);
      history(via,[...resp(sentValues,true),end]);
      for(let i=0;i<seq.length;i++) history(via,[...seq.slice(0,i),abort,end]);
    }
  }
  function cases(rows) {
    for(const via of [false,true]) for(const xs of rows) history(via,xs);
  }
  function recursive(method,...args) {
    const top=calls[position++];
    assert.equal(top.name,"next",path);
    assert.deepEqual(top.args,[],path);
    assert.equal(top.inner.length,1,path);
    const nested=top.inner[0];
    assert.equal(nested.name,method,path);
    assert.deepEqual(nested.args,args,path);
    assert.equal(nested.self,setup(top.self),path);
    assert.equal(nested.error,top.error,path);
    assert.equal(top.check.error,ctx.TypeError,path);
    assert.equal(Object.getPrototypeOf(top.error),ctx.TypeError.prototype,path);
    assert.ok(!signals.has(top.error),path);
    signals.add(top.error);
    assert.equal(nested.inner.length,0,path);
    assert.equal(nested.gc+top.gc,0,path);
  }
  function finish() {
    assert.equal(position,calls.length,path);
    assert.equal(collections.length,9,path);
    assert.deepEqual(collections,checkedGc,path);
  }
  return {history,suite,cases,recursive,finish};
}

export function iteration(ctx,{path}) {
  const events=trace(ctx,path);
  return {
    before:events.before,
    finish() {
      events.detach();
      const {history,suite,cases,recursive,finish}=expect(ctx,path,events);
      history(false,values(1));
      const u=undefined;
      suite(false,[u]);
      suite(false,[1,u]);
      suite(false,[1,2,u]);
      suite(false,[1,2,3]);
      suite(false,[1]);
      suite(false,[1,u],[1,"foo"]);
      suite(false,[1,2,u],[1,2,"foo"]);
      suite(false,[0,1,2,3,u]);
      const four=["fee","fi","fo","fum"];
      suite(true,[...four,u]);
      suite(true,["fee","fi",u,u,u]);
      suite(true,[...four,u]);
      suite(true,[...four,"I smell the blood of an Englishman",u]);
      suite(true,[...four,u]);
      suite(true,["Be he live","or be he dead","I'll grind his bones","to make my bread",u]);
      suite(true,[...four,u]);
      suite(false,["baz","qux",u]);
      suite(true,[1,2,u]);
      suite(false,[1,2,1,u]);
      suite(false,[2,NaN,u],[2,"1foo3",u]);
      suite(false,[2,NaN],[2,"1foo3"]);
      suite(false,[2,NaN,5,NaN,u],[2,"1foo3",5,"4foo6",u]);
      for(let i=0;i<3;i++) suite(false,[2,NaN,5,NaN,NaN],[2,"1foo3",5,"4foo6","foofoo"]);
      suite(false,[u]);
      suite(false,[u]);
      suite(false,[1,u]);
      suite(true,[3,u]);
      suite(true,[42,u]);

      const a=next(1),b=next(2),c=next(3),d=next(4),f=next(5),echo=sent(1,signal);
      cases([
        values(1,2,3),
        [abort,end],
        [a,abort,end],
        [a,b,echo,c,end,end],
        [a,b,echo,c,abort,end],
        [a,b,echo,abort,end],
      ]);
      cases([
        values(1,2,3,4),
        [abort,end],
        [a,abort,end],
        [a,b,sent(1,3),pending(1),end],
        [a,b,sent(1,3),override,end],
        [a,b,c,abort,end],
        [a,b,c,d,abort,end],
      ]);
      cases([
        values(1,2,3,4,5),
        [abort,end],
        [a,sent(1,4),pending(1),end],
        [a,sent(1,4),override,end],
        [a,b,echo,c,d,f,end,end],
        [a,b,echo,sent(2,4),pending(2),end],
        [a,b,echo,c,sent(2,4),pending(2),end],
      ]);
      recursive("next");
      recursive("next",42);
      recursive("throw",1);
      finish();
    }
  };
}
