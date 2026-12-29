import assert from "node:assert/strict";

// The four identities in order of construction are fixed, fixed with
// offset, tracking, tracking with offset. Preserve repeated calls to the
// same identity, including when all four views temporarily have length 0.
const sizes = [4,3,1,0,6];
export function schedule(method,size) {
  if (["includes","indexOf","lastIndexOf"].includes(method)) {
    // Each group repeats the search on one view with different needles
    // and offsets. At one cell includes probes only the three empty views.
    if (size === 1) return method === "includes" ? [0,1,3] : [0,1,3,2];
    if (size === 0) return [0,1,3,2,2];
    const counts = size === 3 ? [1,1,2,3] : size === 6 ? [3,4,3,4] :
      method === "includes" ? [6,7,6,7] :
      method === "indexOf" ? [9,5,4,5] : [9,5,7,6];
    return counts.flatMap((n,i) => Array(n).fill(i));
  }
  const doubled = method === "some" || method === "every";
  if (doubled) {
    if (size >= 4) return [0,0,1,1,2,2,3,3];
    return size === 3 ? [0,1,2,2,3,3] : [0,1,3,2,2];
  }
  if (size === 1 && ["reduce","reduceRight","forEach"].includes(method)) return [0,1,2];
  return size < 2 ? [0,1,3,2] : [0,1,2,3];
}

export function block(method,size,big) {
  return Array.from({length:size},(_,i) => {
    const n = method === "indexOf" || method === "lastIndexOf" ? Math.floor(i/2) :
      method === "filter" ? i :
      method.startsWith("find") && size === 6 ? [0,0,0,0,2,4][i] : 2*i;
    return big ? BigInt(n) : n;
  });
}

function expected(method,values,second) {
  const fold = method === "reduce" || method === "reduceRight";
  const reverse = method.startsWith("findLast") || method === "reduceRight";
  const calls = [], array = [];
  let result = method === "every" ? true : method === "some" ? false :
    method.endsWith("Index") ? -1 : fold ? "initial value" : undefined;
  for (let j=0; j<values.length; j++) {
    const i = reverse ? values.length-1-j : j;
    const v = values[i], n = Number(v);
    let answer;
    if (method === "map") answer = typeof v === "bigint" ? v+1n : v+1;
    if (method === "filter") answer = n % 2 === 0;
    if (method.startsWith("find")) answer = n === 2 || n === 4;
    if (method === "some") answer = second ? n > 10 : n % 3 === 0;
    if (method === "every") answer = second ? n % 2 === 0 : n % 3 === 0;
    calls.push({i,v,answer,acc:result});
    if (fold) result = answer;
    if (method === "map") array.push(answer);
    if (method === "filter" && answer) array.push(v);
    if ((method === "some" && answer) || (method === "every" && !answer)) {
      result = answer;
      break;
    }
    if (method.startsWith("find") && answer) {
      result = method.endsWith("Index") ? i : v;
      break;
    }
  }
  return {calls,fold,result:method === "map" || method === "filter" ? array : result};
}

// Every value in this fragment is a small nonnegative integer or
// BigInt. No NaN, holes or object-to-primitive hooks are admitted.
export function locate(method,values,args) {
  if (method === "join") {
    assert.equal(args.length,0);
    let text = "";
    for (const v of values) text += (text.length ? "," : "") + String(v);
    return text;
  }
  const back = method === "lastIndexOf", test = method === "includes";
  const [needle,from=back ? values.length-1 : 0] = args;
  assert.ok(args.length === 1 || args.length === 2);
  assert.ok(Number.isSafeInteger(from));
  assert.ok(needle === undefined || typeof needle === "bigint" || Number.isSafeInteger(needle));
  const at = from < 0 ? values.length+from : from;
  const start = back ? Math.min(at,values.length-1) : Math.max(0,at);
  for (let i=start; i>=0 && i<values.length; i+=back ? -1 : 1) {
    if (values[i] === needle) return test ? true : i;
  }
  return test ? false : -1;
}

// Observe the real iterator in situ, retaining its identity and prototype.
// Ignore internal array iteration (including entry destructuring) by identity.
function watchViews(ctx,method,path) {
  const cursors = new WeakMap(), pairs = new WeakSet();
  const prototype = Object.getPrototypeOf(ctx.Array.prototype.values.call([]));
  let current;
  prototype.next = new Proxy(prototype.next,{
    apply(fn,self,args) {
      const state = cursors.get(self);
      if (!state) return Reflect.apply(fn,self,args);
      assert.equal(args.length,0,path);
      assert.equal(state,current,path);
      assert.ok(!state.done,path);
      const result = Reflect.apply(fn,self,args);
      const {index,values} = state;
      assert.equal(result.done,index === values.length,path);
      if (result.done) {
        assert.equal(result.value,undefined,path);
        state.done = true;
      } else {
        if (method === "entries") {
          const pair = result.value;
          assert.equal(Object.getPrototypeOf(pair),ctx.Array.prototype,path);
          assert.ok(Array.isArray(pair) && !pairs.has(pair),path);
          pairs.add(pair);
          assert.deepEqual(Array.from(pair),[index,values[index]],path);
        } else assert.equal(result.value,method === "keys" ? index : values[index],path);
        state.index++;
      }
      return result;
    }
  });
  ctx.Array.from = new Proxy(ctx.Array.from,{
    apply(fn,self,args) {
      const state = cursors.get(args[0]);
      if (!state) return Reflect.apply(fn,self,args);
      assert.equal(method,"keys",path);
      assert.equal(state,current,path);
      assert.equal(self,ctx.Array,path);
      assert.equal(args.length,1,path);
      assert.ok(!state.copied && !state.done && state.index === 0,path);
      const result = Reflect.apply(fn,self,args);
      assert.ok(state.done,path);
      assert.equal(Object.getPrototypeOf(result),ctx.Array.prototype,path);
      assert.deepEqual(Array.from(result),Array.from(state.values.keys()),path);
      state.copied = true;
      return result;
    },
  });
  return {
    ready() {
      if (!current) return;
      assert.ok(current.done,path);
      assert.equal(current.copied,method === "keys",path);
    },
    record(cursor,values) {
      assert.ok(!cursors.has(cursor),path);
      assert.equal(Object.getPrototypeOf(cursor),prototype,path);
      current = {values,index:0,done:false,copied:false};
      cursors.set(cursor,current);
      return cursor;
    }
  };
}

// Observe ordinary species lookup without changing the constructor or
// the identity of the callback's receiver. Forward inherited descriptors
// with the original this. Only installed around the method in realm two.
function watchSpecies(ctx,self,C,method,length,invalid,count,path) {
  const symbol = ctx.Symbol.species;
  let stage = 0;
  const timing = () => {
    assert.ok(!invalid,path);
    assert.equal(count(),method === "map" ? 0 : length,path);
  };
  assert.ok(!Object.hasOwn(self,"constructor") && !Object.hasOwn(C,symbol),path);
  Object.defineProperty(self,"constructor",{configurable:true,get() {
    timing();
    assert.equal(this,self,path);
    assert.equal(stage++,0,path);
    const selected = Reflect.get(Object.getPrototypeOf(self),"constructor",this);
    assert.equal(selected,C,path);
    return selected;
  }});
  Object.defineProperty(C,symbol,{configurable:true,get() {
    timing();
    assert.equal(this,C,path);
    assert.equal(stage++,1,path);
    const selected = Reflect.get(Object.getPrototypeOf(C),symbol,this);
    assert.equal(selected,C,path);
    return selected;
  }});
  return {
    callback() { assert.equal(stage,method === "map" ? 2 : 0,path); },
    finish() {
      delete C[symbol];
      delete self.constructor;
      assert.equal(stage,invalid ? 0 : 2,path);
    }
  };
}

// Only used in the second realm. No callback is evaluated twice.
export function observeStable(ctx,path,roster,{typed=false}={}) {
  const method = path.split("/").at(-2);
  const iter = typed && ["entries","keys","values"].includes(method)
    ? watchViews(ctx,method,path) : undefined;
  const buffers = new Set(), destinations = new WeakSet();
  let index = 0, phase = 0, count = 0, views = new Map(), buffer;
  const size = () => sizes[phase];
  const order = () => {
    if (iter && method === "entries" && size() < 4) {
      // Invalid entry calls are repeated as the argument to Array.from.
      return size() === 3 ? [0,1,0,1,2,3] : [0,1,3,0,1,3,2];
    }
    if (typed && size() === 1 && ["reduce","reduceRight","forEach"].includes(method)) return [0,1,3,2];
    return schedule(method,size());
  };
  const ready = () => {
    iter?.ready();
    assert.equal(count,order().length,path);
    assert.equal(views.size,4,path);
  };
  const proto = ctx.ArrayBuffer.prototype;
  proto.resize = new Proxy(proto.resize,{
    apply(fn,self,args) {
      ready();
      assert.equal(self,buffer,path);
      const C = roster[index], width = C.BYTES_PER_ELEMENT;
      const before = Array.from(new C(buffer)), next = sizes[phase+1];
      assert.equal(args.length,1,path);
      assert.equal(args[0],next*width,path);
      const result = Reflect.apply(fn,self,args);
      const zero = C.name.includes("Big") ? 0n : 0;
      assert.deepEqual(Array.from(new C(buffer)),Array.from({length:next},(_,i) => before[i] ?? zero),path);
      phase++;
      count = 0;
      return result;
    }
  });
  const methods = typed ? Object.getPrototypeOf(ctx.Int8Array.prototype) : ctx.Array.prototype;
  methods[method] = new Proxy(methods[method],{
    apply(fn,self,args) {
      if (!ArrayBuffer.isView(self)) return Reflect.apply(fn,self,args);
      if (buffer && self.buffer !== buffer) {
        ready();
        assert.equal(phase,sizes.length-1,path);
        index++;
        phase = count = 0;
        views = new Map();
        buffer = undefined;
      }
      const C = roster[index];
      assert.ok(C && self.constructor === C,path);
      if (!buffer) {
        buffer = self.buffer;
        assert.ok(!buffers.has(buffer),path);
        buffers.add(buffer);
        assert.equal(buffer.maxByteLength,8*C.BYTES_PER_ELEMENT,path);
      }
      const shape = order()[count];
      assert.notEqual(shape,undefined,path);
      if (!views.has(shape)) views.set(shape,self);
      assert.equal(views.get(shape),self,path);
      assert.equal(new Set(views.values()).size,views.size,path);
      const words = block(method,size(),C.name.includes("Big"));
      assert.deepEqual(Array.from(new C(buffer)),words,path);
      const offset = 2*(shape%2);
      // Direct methods first validate the receiver. A tracking view
      // starting at the new end is live, one starting beyond it is not.
      const outside = size() < (shape < 2 ? 4 : offset);
      if (typed) {
        assert.equal(Object.getPrototypeOf(self),C.prototype,path);
        assert.equal(self.byteOffset,outside ? 0 : offset*C.BYTES_PER_ELEMENT,path);
        assert.equal(self.buffer.byteLength,size()*C.BYTES_PER_ELEMENT,path);
      }
      const limit = shape < 2 ? size() < 4 ? 0 : 4 : size();
      const values = words.slice(offset,limit);
      assert.equal(self.length,values.length,path);
      for (let i=0; i<values.length; i++) assert.equal(self[i],values[i],path);
      function rejectInvalid(visits) {
        try {
          Reflect.apply(fn,self,args);
        } catch (error) {
          assert.equal(Object.getPrototypeOf(error),ctx.TypeError.prototype,path);
          assert.equal(visits(),0,path);
          throw error;
        }
        assert.fail("out-of-bounds typed method returned normally: " + path);
      }
      if (iter) {
        iter.ready();
        count++;
        assert.equal(args.length,0,path);
        if (outside) return rejectInvalid(() => 0);
        return iter.record(Reflect.apply(fn,self,args),values);
      }
      if (["join","includes","indexOf","lastIndexOf"].includes(method)) {
        count++;
        if (typed && method !== "join") {
          assert.ok(args.length === 1 || args.length === 2,path);
          if (args[0] !== undefined) {
            assert.equal(typeof args[0],C.name.includes("Big") ? "bigint" : "number",path);
            assert.ok([0,1,2,4,8].includes(Number(args[0])),path);
          }
          if (args.length === 2) assert.ok(Number.isSafeInteger(args[1]),path);
          if (outside) {
            const target = method === "includes" ? 2 : size() === 3 ? 1 : 0;
            assert.equal(args.length,1,path);
            assert.equal(Number(args[0]),target,path);
          }
        }
        if (typed && method === "join") assert.equal(args.length,0,path);
        if (typed && outside) return rejectInvalid(() => 0);
        const want = locate(method,values,args);
        const value = Reflect.apply(fn,self,args);
        assert.equal(value,want,path);
        return value;
      }
      const plan = expected(method,values,count > 0 && order()[count-1] === shape);
      count++;
      assert.equal(args.length,plan.fold ? 2 : 1,path);
      if (plan.fold) assert.equal(args[1],"initial value",path);
      let visits = 0, inside = false;
      const species = typed && (method === "map" || method === "filter")
        ? watchSpecies(ctx,self,C,method,values.length,outside,() => inside ? -1 : visits,path)
        : undefined;
      args[0] = new Proxy(args[0],{
        apply(callback,receiver,params) {
          species?.callback();
          const event = plan.calls[visits++];
          assert.ok(event,path);
          assert.equal(receiver,undefined,path);
          assert.equal(params.length,plan.fold ? 4 : 3,path);
          const shift = Number(plan.fold);
          if (plan.fold) assert.equal(params[0],event.acc,path);
          assert.equal(params[shift],event.v,path);
          assert.equal(params[shift+1],event.i,path);
          assert.equal(params[shift+2],self,path);
          inside = true;
          const answer = Reflect.apply(callback,receiver,params);
          inside = false;
          assert.equal(answer,event.answer,path);
          return answer;
        }
      });
      let value;
      try {
        if (typed && outside) return rejectInvalid(() => visits);
        value = Reflect.apply(fn,self,args);
      } finally {
        species?.finish();
      }
      assert.equal(visits,plan.calls.length,path);
      if (species) {
        assert.ok(ArrayBuffer.isView(value),path);
        assert.equal(value.constructor,C,path);
        assert.equal(Object.getPrototypeOf(value),C.prototype,path);
        assert.notEqual(value.buffer,buffer,path);
        assert.ok(!destinations.has(value.buffer),path);
        destinations.add(value.buffer);
        assert.equal(value.buffer.resizable,false,path);
        assert.equal(value.byteOffset,0,path);
        assert.equal(value.buffer.byteLength,plan.result.length*C.BYTES_PER_ELEMENT,path);
        assert.deepEqual(Array.from(value),plan.result,path);
        assert.deepEqual(Array.from(new C(buffer)),words,path);
      } else if (Array.isArray(plan.result)) {
        assert.ok(Array.isArray(value) && Object.getPrototypeOf(value) === methods,path);
        assert.deepEqual(Array.from(value),plan.result,path);
      } else assert.equal(value,plan.result,path);
      return value;
    }
  });
  return completion => {
    if (typed) assert.equal(completion,undefined,path);
    ready();
    assert.equal(phase,sizes.length-1,path);
    assert.equal(buffers.size,roster.length,path);
  };
}
