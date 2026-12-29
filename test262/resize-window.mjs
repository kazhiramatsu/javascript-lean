import assert from "node:assert/strict";

// Scope each trace to one constructor. Small integers index views in
// declaration order. Length and value reads reference *saved* outputs.
const all = [0,1,2,3];
const lengths = (...ids) => ids.map(id => ({length:id}));
const resize = size => ({resize:size});
const tail = id => ({id,start:id%2 ? -1 : -2});
function sequence(copy) {
  if (copy) return [
    ...all,resize(3),...all,resize(1),...all,resize(0),...all,
    ...all.map(id => ({values:id})),resize(6),...all,
  ];
  return [
    ...all,...all.map(tail),resize(3),...all,...lengths(0,1),tail(2),tail(3),
    resize(1),0,2,1,...lengths(0,1,3),resize(0),0,2,1,3,...lengths(0,1,3),
    resize(6),...all,...lengths(...all),
  ];
}

function geometry(id,size) {
  const offset = id%2 ? 2 : 0, end = id < 2 ? 4 : size;
  const live = offset <= size && end <= size;
  return {offset,live,count:live ? end-offset : 0};
}

// Forward inherited getters with the real receiver. No replacement
// constructor or constructor proxy is needed to distinguish validation
// failures from failures in InitializeTypedArrayFromArrayBuffer.
function select(ctx,self,C,suppressed,path) {
  const symbol = ctx.Symbol.species;
  let stage = 0;
  const install = (target,property,at) => {
    assert.ok(!Object.hasOwn(target,property),path);
    Object.defineProperty(target,property,{configurable:true,get() {
      assert.ok(!suppressed,path);
      assert.equal(this,target,path);
      assert.equal(stage++,at,path);
      const chosen = Reflect.get(Object.getPrototypeOf(this),property,this);
      assert.equal(chosen,C,path);
      return chosen;
    }});
  };
  install(self,"constructor",0);
  install(C,symbol,1);
  return () => {
    delete self.constructor;
    delete C[symbol];
    assert.equal(stage,suppressed ? 0 : 2,path);
  };
}

// Installed only in the second realm. Original calls, errors, helper
// results and source writes are forwarded once. Do not observe constructor
// arity: supplying explicit undefined for an omitted end has no observable
// effect for the pinned constructors and their empty subclasses.
export function observeWindow(ctx,path,roster) {
  const method = path.split("/").at(-2), copy = method === "slice";
  const proto = Object.getPrototypeOf(ctx.Int8Array.prototype);
  const plan = sequence(copy);
  const outputs = new WeakSet(), stores = new WeakSet();
  let index = 0, cursor = 0, size, C, width, buffer, words;
  let current, receivers, saved, writes, writer;
  const ready = () => {
    assert.equal(current,undefined,path);
    assert.equal(writes,size === 4 || (!copy && size === 6) ? size : 0,path);
  };
  const next = () => {
    ready();
    assert.ok(cursor < plan.length,path);
    return plan[cursor++];
  };
  const data = () => Array.from(new C(buffer));
  const finish = () => {
    ready();
    assert.equal(cursor,plan.length,path);
    assert.equal(size,6,path);
    assert.equal(new Set(receivers).size,4,path);
    assert.equal(new Set(saved).size,4,path);
    assert.deepEqual(data(),words,path);
    index++;
  };
  ctx.CreateResizableArrayBuffer = new Proxy(ctx.CreateResizableArrayBuffer,{
    apply(fn,self,args) {
      if (buffer) finish();
      C = roster[index];
      assert.ok(C,path);
      width = C.BYTES_PER_ELEMENT;
      cursor = 0;
      size = 4;
      receivers = [];
      writes = 0;
      writer = undefined;
      saved = [];
      assert.deepEqual(Array.from(args),[4*width,8*width],path);
      buffer = Reflect.apply(fn,self,args);
      assert.equal(buffer.resizable,true,path);
      assert.equal(buffer.byteLength,4*width,path);
      assert.equal(buffer.maxByteLength,8*width,path);
      assert.ok(!stores.has(buffer),path);
      stores.add(buffer);
      words = Array(4).fill(C.name.includes("Big") ? 0n : 0);
      assert.deepEqual(data(),words,path);
      return buffer;
    },
  });
  ctx.MayNeedBigInt = new Proxy(ctx.MayNeedBigInt,{
    apply(fn,self,args) {
      const [ta,n] = args;
      if (!writer) writer = ta;
      assert.equal(ta,writer,path);
      assert.ok(size === 4 || (!copy && size === 6),path);
      assert.equal(args.length,2,path);
      assert.equal(writer.buffer,buffer,path);
      assert.equal(writer.constructor,C,path);
      assert.equal(writer.length,size,path);
      const i = copy ? n : n/2;
      assert.ok(Number.isInteger(i) && 0 <= i && i < size,path);
      assert.equal(i,writes++,path);
      const value = Reflect.apply(fn,self,args);
      assert.equal(value,C.name.includes("Big") ? BigInt(n) : n,path);
      words[i] = value;
      return value;
    },
  });
  const buffers = ctx.ArrayBuffer.prototype;
  buffers.resize = new Proxy(buffers.resize,{
    apply(fn,self,args) {
      const target = next().resize;
      assert.equal(self,buffer,path);
      assert.deepEqual(Array.from(args),[target*width],path);
      assert.deepEqual(data(),words,path);
      const result = Reflect.apply(fn,self,args);
      const zero = C.name.includes("Big") ? 0n : 0;
      size = target;
      writes = 0;
      words = Array.from({length:size},(_,i) => words[i] ?? zero);
      assert.equal(buffer.byteLength,size*width,path);
      assert.deepEqual(data(),words,path);
      return result;
    },
  });
  proto[method] = new Proxy(proto[method],{
    apply(fn,self,args) {
      const item = next();
      const id = Number.isInteger(item) ? item : item.id;
      const start = item.start ?? 0;
      assert.ok(all.includes(id),path);
      assert.deepEqual(Array.from(args),copy ? [] : [start],path);
      assert.equal(self.constructor,C,path);
      assert.notEqual(self,writer,path);
      assert.equal(self.buffer,buffer,path);
      if (receivers[id]) assert.equal(self,receivers[id],path);
      else receivers[id] = self;
      assert.deepEqual(data(),words,path);
      const {offset,live,count} = geometry(id,size);
      assert.equal(self.byteOffset,live ? offset*width : 0,path);
      assert.equal(self.length,count,path);
      const first = start < 0 ? Math.max(count+start,0) : start;
      const failValidation = copy && !live;
      const failConstructor = !copy && offset+first > size;
      const done = select(ctx,self,C,failValidation,path);
      let result;
      try {
        result = Reflect.apply(fn,self,args);
      } catch (error) {
        assert.ok(failValidation || failConstructor,path);
        const expected = failValidation ? ctx.TypeError : ctx.RangeError;
        assert.equal(Object.getPrototypeOf(error),expected.prototype,path);
        throw error;
      } finally {
        done();
        assert.deepEqual(data(),words,path);
      }
      assert.ok(!failValidation && !failConstructor,path);
      assert.equal(Object.getPrototypeOf(result),C.prototype,path);
      assert.ok(!outputs.has(result) && !receivers.includes(result),path);
      outputs.add(result);
      if (copy) {
        assert.ok(!stores.has(result.buffer),path);
        stores.add(result.buffer);
        assert.equal(result.buffer.resizable,false,path);
        assert.equal(result.buffer.byteLength,count*width,path);
        assert.equal(result.byteOffset,0,path);
      } else {
        assert.equal(result.buffer,buffer,path);
        assert.equal(result.byteOffset,(offset+first)*width,path);
      }
      const values = words.slice(offset+first,offset+count);
      assert.deepEqual(Array.from(result),values,path);
      const keep = size === 4 && start === 0;
      if (keep) saved[id] = result;
      current = {result,id,values:values.map(Number),keep};
      return result;
    },
  });
  ctx.ToNumbers = new Proxy(ctx.ToNumbers,{
    apply(fn,self,args) {
      const entry = current;
      current = undefined;
      const id = entry ? entry.id : next().values;
      const expected = entry ? entry.result : saved[id];
      assert.equal(args.length,1,path);
      assert.equal(args[0],expected,path);
      const values = Reflect.apply(fn,self,args);
      const want = entry ? entry.values : all.slice(id%2 ? 2 : 0);
      assert.deepEqual(Array.from(values),want,path);
      if (entry?.keep && !copy) {
        Object.defineProperty(expected,"length",{configurable:true,get() {
          assert.equal(this,saved[id],path);
          assert.equal(next().length,id,path);
          const n = Reflect.get(proto,"length",this);
          assert.equal(n,geometry(id,size).count,path);
          return n;
        }});
      }
      return values;
    },
  });
  return completion => {
    assert.equal(completion,undefined,path);
    finish();
    assert.equal(index,roster.length,path);
  };
}
