import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { observeResize } from "./iterator-resize.mjs";
import { constructors, verifyResizeHelpers } from "./for-of-resize.mjs";

// Install in a fresh second realm after the unmodified test has succeeded.
// The Lean reader consumes the test source independently of this selector.
const pattern = /^test\/built-ins\/TypedArray\/prototype\/([a-zA-Z]+)\/resizable-buffer-(grow|shrink)-mid-iteration\.js$/;
const callbacks = new Set(["every","filter","find","findIndex","findLast","findLastIndex",
  "forEach","map","reduce","reduceRight","some"]);

export function rabProfile(path) {
  const method = pattern.exec(path)?.[1];
  if (["keys","values","entries"].includes(method)) return "typedRABIterator";
  if (callbacks.has(method)) return "typedRABCallback";
}

export function rabMetadata(row,profile) {
  const {path} = row;
  assert.ok(profile && profile === rabProfile(path),path);
  const includes = ["compareArray.js","resizableArrayBufferUtils.js"];
  assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.features,row.includes,row.harness],
    ["positive",null,["sloppy","strict"],[],["resizable-arraybuffer"],includes,
     ["assert.js","sta.js",...includes]],path);
}

export function typedRABPlan(row,source,harness,profile) {
  const {path} = row;
  rabMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,path);
  verifyResizeHelpers(row,harness);
  const [,method,direction] = pattern.exec(path);
  return ctx => {
    const roster = constructors(ctx,path);
    if (profile === "typedRABIterator") return observeIterator(ctx,path,roster,method);
    return observeDirect(ctx,path,roster,method,direction === "grow");
  };
}

// These methods capture the internal length at entry. They read every
// index, including invalid ones. An invalid fixed view loses all indices.
export function typedRABSteps(method,grow) {
  const reverse = method.startsWith("findLast") || method === "reduceRight";
  const shapes = [[true,0,2],[true,2,1],[false,0,2],[false,2,1]];
  if (!grow && ["findLastIndex","reduceRight"].includes(method)) shapes.splice(3,0,[false,0,1,2]);
  return shapes.map(([fixed,offset,trigger,size=grow ? 5 : 3]) => {
    const length = 4 - offset;
    const indices = Array.from({length},(_,i) => reverse ? length-1-i : i);
    const values = indices.map((index,i) => {
      const extent = i < trigger ? 4 : size;
      if (fixed ? extent < 4 : index + offset >= extent) return undefined;
      return 2*(offset + index);
    });
    return {fixed,offset,trigger,size,length,indices,values};
  });
}

function observeDirect(ctx,path,roster,method,grow) {
  const steps = typedRABSteps(method,grow);
  const map = method === "map", filter = method === "filter";
  const fold = method === "reduce" || method === "reduceRight";
  const predicate = method === "every" || fold;
  const typed = Object.getPrototypeOf(ctx.Int8Array);
  const proto = typed.prototype;
  const buffers = new Set(), logs = new Set();
  let created = 0, state;
  function complete() {
    if (!state) return;
    const {buffer,width,step,log,index,changes,converted,done,reading,species} = state;
    assert.ok(done && !reading,path);
    assert.equal(index,step.length,path);
    assert.equal(changes,1,path);
    assert.equal(buffer.byteLength,step.size * width,path);
    assert.deepEqual([...log],step.values,path);
    assert.equal(converted,filter,path);
    assert.equal(species,map || filter,path);
  }
  ctx.CreateRabForTest = new Proxy(ctx.CreateRabForTest,{
    apply(fn,self,args) {
      complete();
      const step = steps[Math.floor(created / roster.length)];
      const C = roster[created++ % roster.length];
      assert.ok(step,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],C,path);
      const width = C.BYTES_PER_ELEMENT;
      const buffer = Reflect.apply(fn,self,args);
      assert.ok(!buffers.has(buffer) && buffer.resizable,path);
      buffers.add(buffer);
      assert.equal(buffer.maxByteLength,8 * width,path);
      assert.equal(buffer.byteLength,4 * width,path);
      assert.deepEqual(Array.from(new C(buffer),Number),[0,2,4,6],path);
      const convert = C.name.includes("Big") ? BigInt : Number;
      state = {buffer,width,step,C,convert,index:0,changes:0,reading:false,done:false,
        species:false,converted:false};
      return buffer;
    },
  });
  const arrayBuffer = ctx.ArrayBuffer.prototype;
  arrayBuffer.resize = new Proxy(arrayBuffer.resize,{
    apply(fn,self,args) {
      const {step,log,width,buffer} = state;
      assert.ok(state.reading && state.collecting,path);
      assert.equal(state.changes++,0,path);
      assert.equal(self,buffer,path);
      assert.equal(state.index+1,step.trigger,path);
      assert.equal(log.length,step.trigger,path);
      assert.deepEqual([...args],[step.size*width],path);
      assert.equal(buffer.byteLength,4*width,path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,undefined,path);
      assert.equal(buffer.byteLength,step.size*width,path);
      return result;
    },
  });
  ctx.CollectValuesAndResize = new Proxy(ctx.CollectValuesAndResize,{
    apply(fn,self,args) {
      assert.ok(state.reading && !state.collected && !state.collecting,path);
      const {step,index,width,buffer} = state;
      const [value,log,source,trigger,size] = args;
      assert.equal(args.length,5,path);
      assert.equal(value,state.value,path);
      assert.equal(source,buffer,path);
      assert.equal(trigger,step.trigger,path);
      assert.equal(size,step.size * width,path);
      if (!index) {
        assert.ok(Array.isArray(log) && !logs.has(log),path);
        logs.add(log);
        state.log = log;
      }
      assert.equal(log,state.log,path);
      assert.deepEqual([...log],step.values.slice(0,index),path);
      state.collecting = true;
      const result = Reflect.apply(fn,self,args);
      state.collecting = false;
      state.collected = true;
      assert.equal(result,true,path);
      assert.deepEqual([...log],step.values.slice(0,index+1),path);
      assert.equal(state.changes,Number(index+1 >= step.trigger),path);
      return result;
    },
  });
  // Relay both lookups through own getters in the observation realm.
  // A default receiver may otherwise take a native fast path. Forward to
  // the unchanged inherited descriptors with the original receiver.
  function relay(sample,C) {
    const species = ctx.Symbol.species;
    assert.ok(!Object.hasOwn(sample,"constructor") && !Object.hasOwn(C,species),path);
    let selected = false;
    function timing() {
      assert.ok(state.active && !state.reading && !state.species,path);
      assert.equal(state.index,map ? 0 : state.step.length,path);
    }
    Object.defineProperty(sample,"constructor",{configurable:true,get() {
      timing();
      assert.ok(!selected,path);
      assert.equal(this,sample,path);
      const result = Reflect.get(Object.getPrototypeOf(sample),"constructor",this);
      assert.equal(result,C,path);
      selected = true;
      return result;
    }});
    Object.defineProperty(C,species,{configurable:true,get() {
      timing();
      assert.ok(selected,path);
      assert.equal(this,C,path);
      const result = Reflect.get(Object.getPrototypeOf(C),species,this);
      assert.equal(result,C,path);
      state.species = true;
      return result;
    }});
    return () => {
      delete C[species];
      delete sample.constructor;
    };
  }
  proto[method] = new Proxy(proto[method],{
    apply(fn,self,args) {
      assert.ok(state && !state.active && !state.done,path);
      const {step,buffer,width,C,convert} = state;
      assert.equal(Object.getPrototypeOf(self),C.prototype,path);
      assert.equal(self.buffer,buffer,path);
      assert.equal(self.byteOffset,step.offset * width,path);
      assert.equal(self.length,step.length,path);
      assert.equal(args.length,fold ? 2 : 1,path);
      if (fold) assert.equal(args[1],"initial value",path);
      assert.equal(args[0],map && !grow ? ctx.ShrinkMidIteration : ctx.ResizeMidIteration,path);
      const callback = new Proxy(args[0],{
        apply(target,receiver,params) {
          const i = state.index;
          assert.ok(state.active && !state.reading && i < step.length,path);
          assert.equal(receiver,undefined,path);
          assert.equal(params.length,fold ? 4 : 3,path);
          if (fold) assert.equal(params[0],i ? true : args[1],path);
          const value = step.values[i] === undefined ? undefined : convert(step.values[i]);
          assert.equal(params.at(-3),value,path);
          assert.equal(params.at(-2),step.indices[i],path);
          assert.equal(params.at(-1),self,path);
          assert.equal(buffer.byteLength,(i < step.trigger ? 4 : step.size)*width,path);
          assert.equal(state.species,map,path);
          state.value = value;
          state.reading = true;
          state.collected = false;
          const answer = Reflect.apply(target,receiver,params);
          assert.ok(state.collected,path);
          assert.equal(answer,map ? (grow ? value : convert(0)) : predicate,path);
          state.reading = false;
          state.index++;
          return answer;
        },
      });
      const restore = map || filter ? relay(self,C) : null;
      state.active = true;
      let result;
      try {
        result = Reflect.apply(fn,self,[callback,...args.slice(1)]);
      } finally {
        state.active = false;
        restore?.();
      }
      assert.equal(state.index,step.length,path);
      if (map || filter) {
        assert.equal(Object.getPrototypeOf(result),C.prototype,path);
        assert.ok(state.species && !buffers.has(result.buffer),path);
        buffers.add(result.buffer);
        assert.equal(result.buffer.resizable,false,path);
        assert.equal(result.byteOffset,0,path);
        const expected = filter ? [] : step.values.map(n => convert(grow ? n : 0));
        assert.deepEqual(Array.from(result),expected,path);
      } else {
        const expected = predicate ? true : method === "some" ? false : method.endsWith("Index") ? -1 : undefined;
        assert.equal(result,expected,path);
      }
      state.done = true;
      state.result = result;
      return result;
    },
  });
  if (filter) ctx.ToNumbers = new Proxy(ctx.ToNumbers,{
    apply(fn,self,args) {
      assert.ok(state.done && !state.converted,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],state.result,path);
      const result = Reflect.apply(fn,self,args);
      assert.ok(Array.isArray(result) && !result.length,path);
      state.converted = true;
      return result;
    },
  });
  return completion => {
    assert.equal(completion,undefined,path);
    complete();
    assert.equal(created,steps.length * roster.length,path);
    assert.equal(logs.size,created,path);
  };
}

// The iterator state and the origin of a thrown TypeError share the
// existing next monitor. Additionally require the direct typed method
// on the expected view and exactly one resize from inside the helper.
function observeIterator(ctx,path,roster,method) {
  const finish = observeResize(ctx,path,roster,method);
  const typed = Object.getPrototypeOf(ctx.Int8Array.prototype);
  let created = 0, state;
  ctx.CreateRabForTest = new Proxy(ctx.CreateRabForTest,{
    apply(fn,self,args) {
      assert.ok(!state || state.done,path);
      const section = Math.floor(created / roster.length);
      const C = roster[created++ % roster.length];
      assert.ok(section < 4,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],C,path);
      const buffer = Reflect.apply(fn,self,args);
      assert.ok(buffer.resizable,path);
      assert.deepEqual(Array.from(new C(buffer),Number),[0,2,4,6],path);
      state = {C,buffer,offset:2*(section%2),changes:0};
      return buffer;
    },
  });
  typed[method] = new Proxy(typed[method],{
    apply(fn,self,args) {
      assert.ok(state && !state.iterator,path);
      const {C,buffer,offset} = state;
      assert.equal(Object.getPrototypeOf(self),C.prototype,path);
      assert.equal(self.buffer,buffer,path);
      assert.equal(self.byteOffset,offset*C.BYTES_PER_ELEMENT,path);
      assert.equal(self.length,4-offset,path);
      assert.equal(args.length,0,path);
      state.iterator = Reflect.apply(fn,self,args);
      return state.iterator;
    },
  });
  const proto = ctx.ArrayBuffer.prototype;
  proto.resize = new Proxy(proto.resize,{
    apply(fn,self,args) {
      assert.ok(state && state.active,path);
      assert.equal(state.changes++,0,path);
      assert.equal(self,state.buffer,path);
      assert.deepEqual([...args],[state.to],path);
      const ret = Reflect.apply(fn,self,args);
      assert.equal(self.byteLength,state.to,path);
      return ret;
    },
  });
  ctx.TestIterationAndResize = new Proxy(ctx.TestIterationAndResize,{
    apply(fn,self,args) {
      assert.ok(state && !state.active && !state.done && state.iterator,path);
      assert.equal(args[0],state.iterator,path);
      assert.equal(args[2],state.buffer,path);
      state.to = args[4];
      state.active = true;
      try {
        return Reflect.apply(fn,self,args);
      } finally {
        state.active = false;
        assert.equal(state.changes,1,path);
        state.done = true;
      }
    },
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(created,4*roster.length,path);
    assert.ok(state.done,path);
    finish();
  };
}
