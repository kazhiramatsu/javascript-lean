import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { Script } from "node:vm";
import { observeSlice } from "./resize-slice.mjs";
import { observeSaved } from "./resize-saved.mjs";
import { observeEdit } from "./resize-edit.mjs";
import { observeFill } from "./resize-fill.mjs";
import { observeAt } from "./resize-at.mjs";
import { observeFloats, observeSearch } from "./resize-search.mjs";
import { observeStable } from "./resize-stable.mjs";
import { observeCallbacks } from "./resize-callback.mjs";
import { constructors, verifyResizeHelpers } from "./for-of-resize.mjs";

const files = new Map([
  ["entries/resizable-buffer-grow-mid-iteration.js","2b1ee89243907f069b62c4d0dac03a6f4cc43ed0044fd4153f9e0fa9bf35b156"],
  ["entries/resizable-buffer-shrink-mid-iteration.js","112d0cf24648a94f022a101810fd38daef3e0083cf48b69b338b158959ca0249"],
  ["entries/resizable-buffer.js","99c99fe9cac79fc988482a08cffe2397ca3420ef8631277fc0b395ed02a98905"],
  ["keys/resizable-buffer-grow-mid-iteration.js","a8b0b7d2cfed389decc58a670657d4f680d58102846012769c587e613a3eab9f"],
  ["keys/resizable-buffer-shrink-mid-iteration.js","a0e9e8d8ce4934394eab5e75f96863e989cd023193c07c0efd38b8452ad26e6c"],
  ["keys/resizable-buffer.js","5324b067bf4fa79b8d6fc65b2b0dd2d611d7cc4279623c581eca3e180b5922f2"],
  ["values/resizable-buffer-grow-mid-iteration.js","85750109fe39a06fc07061591a616cb3a4e56327acf82657aa17a35cb16e3858"],
  ["values/resizable-buffer-shrink-mid-iteration.js","de381f006680402b748f6616cc872fbf25aa50ebee28921a0a06e2a8b0b55fd9"],
  ["values/resizable-buffer.js","a0032919c96ad87d6d4a7cb6ae682f06e3f198ca1b08e6999f9675fff5ecb5e1"],
]);

const callbacks = new Map([
  ["every/resizable-buffer-grow-mid-iteration.js","8e8a00007b21cfa2433bb519d3ecf380d4c8f1069e3bbde19e03021fb29a94db"],
  ["every/resizable-buffer-shrink-mid-iteration.js","e557992b598bfe89e119d7f40f70037c0acd85a7b6728369d0a54aabc481531a"],
  ["filter/resizable-buffer-grow-mid-iteration.js","fc104d445e3db87995ebe873ab448b9ade80843dc5740ad481eb07676164e898"],
  ["filter/resizable-buffer-shrink-mid-iteration.js","cda31b78caeb160e35faa91ec2e360cecd1e636e73e5d03db00f670d41d3a633"],
  ["find/resizable-buffer-grow-mid-iteration.js","42ca1e689152410e146cf4057ce2e5723553137fc19a8367d3f2c8bfdb3571a2"],
  ["find/resizable-buffer-shrink-mid-iteration.js","e2107b30f257ed0e8267634502af3a750c2a83323d147e7091f07e08237d5b56"],
  ["findIndex/resizable-buffer-grow-mid-iteration.js","6ccecdb9abf971d1b3e9b8dfb43c1b9bf5ee133d4ce56b6b39f23adb305bb5de"],
  ["findIndex/resizable-buffer-shrink-mid-iteration.js","01eceab38752983d55a5f653ee8b8f78327861e1eb7c7155224dcfb9d55b9d50"],
  ["findLast/resizable-buffer-grow-mid-iteration.js","ba180a9b84ec75ff42ddeb101956ea80310cc55fe600306533f825f2ddc932e5"],
  ["findLast/resizable-buffer-shrink-mid-iteration.js","f53e774e65f3f7ea10b0b4c5277dece7e2565c706b27466b639210371adebe59"],
  ["findLastIndex/resizable-buffer-grow-mid-iteration.js","d23f8af00c29147037f36f7250c19514ec839117b286464dd77d9cf0afb5f796"],
  ["findLastIndex/resizable-buffer-shrink-mid-iteration.js","2e66ebfbb6558807917579c9628441d6c235c2b02eb40d734575329f31c58ec0"],
  ["forEach/resizable-buffer-grow-mid-iteration.js","8712a7fc92ff597612b6f02a4df5a96f5bd41ce149d2fa4f11a6f35297ddfe2d"],
  ["forEach/resizable-buffer-shrink-mid-iteration.js","9644eab7411f5d29e546814cc9fd451717d3e8a0f91ce604879dc0f9b92a08b6"],
  ["map/resizable-buffer-grow-mid-iteration.js","c1ace366e6c8d70db3c54cb9d6da3ec6b367adec3e6efd9846e0fcebe29f26a9"],
  ["map/resizable-buffer-shrink-mid-iteration.js","5383a8f35c74d83dfbd712863e81f8e2af9da87202b3d268435b5869f2e6a07a"],
  ["reduce/resizable-buffer-grow-mid-iteration.js","2a8de3c65082a67699ef8c1b76e4790f3d564212fd4bad6921f49aa723f3ee1b"],
  ["reduce/resizable-buffer-shrink-mid-iteration.js","e85ec76ce663315ea1d3b1da10c66f6f09fbe2eeb9d5175f3c31c046eb048996"],
  ["reduceRight/resizable-buffer-grow-mid-iteration.js","cd8c593ebbf5db31fc9debda8a76d5e138c9c1e202a2e75f6121e28bbe866164"],
  ["reduceRight/resizable-buffer-shrink-mid-iteration.js","c7f2d226b392c74aa6e066a112f162eb4316651232ef209dd2048b9236e09da1"],
  ["some/resizable-buffer-grow-mid-iteration.js","8bb3219d15f25b01cacfbba37860a55009d02edb606232439d07964cb23d277d"],
  ["some/resizable-buffer-shrink-mid-iteration.js","30a5ae5c7cedd95f44dcaaeeb6debd3e4099b726d469c3f1ccd31d20c650e98a"],
]);

const stable = new Map([
  ["fill/typed-array-resize.js",{sha256:"f0a4bf72f25ba121d96993706af252b08172440c1e23085e6a7603651390b277",profile:"iteratorFillResize"}],
  ["copyWithin/resizable-buffer.js",{sha256:"05173b60c29d5b1b202bb5f0731df2cd38ce39f01a53f5be14008b7e6e969a93",profile:"iteratorResizeEdit"}],
  ["fill/resizable-buffer.js",{sha256:"5e45faa6b8dafe0a7fcea367e83cc56fe590a3cefa593851ef0736c8fe6b8228",profile:"iteratorResizeEdit"}],
  ["reverse/resizable-buffer.js",{sha256:"4f262b37d6477f62423f3d2a434ab4d0368046c44351ef424ca120d62d9dd732",profile:"iteratorResizeEdit"}],
  ["slice/resizable-buffer.js",{sha256:"9ffe7856d86850dbcdd7d43955cc16f868c0d0b63946f1ab11fb7a9013c34b18",profile:"iteratorSavedSlice"}],
  ["slice/coerced-start-end-grow.js",{sha256:"f3bd2154fe4107e12f3f548ef22ffe2dbbad10cfff82fe38a461c813d75fa60d",profile:"iteratorResizeSlice"}],
  ["slice/coerced-start-end-shrink.js",{sha256:"bdf91a1f0517fa8c92e6de49add9d23392181b188e8209752756b946708f85ac",profile:"iteratorResizeSlice"}],
  ["at/coerced-index-resize.js",{sha256:"80716d5a07ff0a427b647167fb427456b7f7287e6c4def8530eba9008b1d838e",profile:"iteratorAt"}],
  ["at/typed-array-resizable-buffer.js",{sha256:"dd5631552811c09019a873d0a0fd3a820f4e31b0d63a0ff681faa76d3fba224a",profile:"iteratorAt"}],
  ["includes/resizable-buffer-special-float-values.js",{sha256:"afeae949d1a8b5fa8a7e4478fb7681d77e5d4909fa743ea38bac6e9e06154f71",profile:"iteratorFloat"}],
  ["indexOf/resizable-buffer-special-float-values.js",{sha256:"e837258e42dc8eeb07b71ca567dcbf368123523833e2727acc1dc1fc706f69df",profile:"iteratorFloat"}],
  ["includes/coerced-searchelement-fromindex-resize.js",{sha256:"e34d8d3aa89a3472516f482f78c9ea4ad58938f89ed4acc3d047435e71eaab2f",profile:"iteratorSearch"}],
  ["indexOf/coerced-searchelement-fromindex-grow.js",{sha256:"5e7140523ddaf88db160df2ac183e5ea7e32ae35d9c20f44ea4817b99c0e4e45",profile:"iteratorSearch"}],
  ["indexOf/coerced-searchelement-fromindex-shrink.js",{sha256:"58ead5a6fe099e88235a99e8ea37b5b0b5d0afdcbd5d3e3a0be21ee9a733ad9b",profile:"iteratorSearch"}],
  ["lastIndexOf/coerced-position-grow.js",{sha256:"61a1c980b541d6b7e8beb726782375106997bc688ece9191fd613011cc5298c9",profile:"iteratorSearch"}],
  ["lastIndexOf/coerced-position-shrink.js",{sha256:"60ca8758bc0fdaca91057adfe2ba6851d13f2f1ff84d929774ac5427a616d2b3",profile:"iteratorSearch"}],
  ["includes/resizable-buffer.js",{sha256:"da489221fcfe59cc967d7567da8614c57a3aa3c84d39e79a53b3e6e6001e797e",profile:"iteratorLocate"}],
  ["indexOf/resizable-buffer.js",{sha256:"240d1db5bb2486a702e778007d75c17e956835abd78c31e0db6b4be5567477b5",profile:"iteratorLocate"}],
  ["join/resizable-buffer.js",{sha256:"bab34d3cb1980d9b962e1d696cc656ab00d4dcc9d6377692b8cb5858da5ae571",profile:"iteratorLocate"}],
  ["lastIndexOf/resizable-buffer.js",{sha256:"09b749af1b71c21d79348aaa1ee74faf47bff807c66a125633f17add16f20501",profile:"iteratorLocate"}],
  ["every/resizable-buffer.js",{sha256:"82c3edb5ea53af2d4c7e21e4e1548bb526d74c389ba7e6b9c64961babd1ef73b",profile:"iteratorStable"}],
  ["find/resizable-buffer.js",{sha256:"cd9535c5771262151c3c555427272d3d6a4a24a8ee318d94455caff7ee54710c",profile:"iteratorStable"}],
  ["findIndex/resizable-buffer.js",{sha256:"8a1fd3caa4aca1c9a0cfd825cc3675f5d677a443660568314963be0cf182ef3c",profile:"iteratorStable"}],
  ["findLast/resizable-buffer.js",{sha256:"fd78620a520574bcaa015bcf82b8b59b6da5022df5fd7ce4fd48e2659c6411eb",profile:"iteratorStable"}],
  ["findLastIndex/resizable-buffer.js",{sha256:"294606b537e04d31a00968e9ebc01fc2e83e2a5893e4e11371db5db2b6fb1d3a",profile:"iteratorStable"}],
  ["some/resizable-buffer.js",{sha256:"7be0221baef9d0451dc3cedd8713b639e2cf1e64fbf7248f0eb1615cdc01dd94",profile:"iteratorStable"}],
  ["filter/resizable-buffer.js",{sha256:"f83c4b38b9f95d5de1a3bc18d1a676bc90d4e41570e90e4c2c76d2f2b4465bff",profile:"iteratorStableArray"}],
  ["forEach/resizable-buffer.js",{sha256:"89ab409e26aa75f40774434207c6b05288fca752842af2eced2f2ea063c95c5e",profile:"iteratorStableArray"}],
  ["map/resizable-buffer.js",{sha256:"62b3f0d455b505d7fa2904a9a5a7c4363cfe6bb90ed3237935bf4fa47f50f436",profile:"iteratorStableArray"}],
  ["reduce/resizable-buffer.js",{sha256:"ef32077b6eb82f97dceef0ab67d74c2c274c8463216ea7ab807f644130c6fe36",profile:"iteratorStableArray"}],
  ["reduceRight/resizable-buffer.js",{sha256:"5afc6c6b72012d297fd37a9e50c61821bf343d8eed27576d8df0b25c5e21fe19",profile:"iteratorStableArray"}],
]);

const root = "test/built-ins/Array/prototype/";
const includes = ["compareArray.js","resizableArrayBufferUtils.js"];

export function resizeObserver(profile) {
  return ["iteratorFillResize","iteratorResizeEdit","iteratorSavedSlice","iteratorResizeSlice","iteratorResize","iteratorRegrow","iteratorResizeCallback",
          "iteratorStable","iteratorStableArray","iteratorLocate","iteratorSearch","iteratorFloat","iteratorAt"].includes(profile);
}

export function resizeProfile(path) {
  const key = path.slice(root.length);
  if (path.startsWith(root) && stable.has(key)) return stable.get(key).profile;
  if (path.startsWith(root) && callbacks.has(key)) return "iteratorResizeCallback";
  if (path.startsWith(root) && files.has(key))
    return key.endsWith("/resizable-buffer.js") ? "iteratorRegrow" : "iteratorResize";
}

export function resizeMetadata(row,profile) {
  const {path} = row;
  assert.ok(profile && profile === resizeProfile(path),path);
  const manifest = profile === "iteratorResizeCallback" ? callbacks : files;
  const key = path.slice(root.length);
  assert.equal(stable.get(key)?.sha256 ?? manifest.get(key),row.sha256,path);
  const required = ["iteratorStable","iteratorLocate","iteratorSearch","iteratorFloat","iteratorAt"].includes(profile) ? includes.slice(1) : includes;
  assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.includes,row.harness],
    ["positive",null,["sloppy","strict"],[],required,["assert.js","sta.js",...required]],path);
}

export function resizePlan(row,source,profile,harness) {
  const {path} = row;
  resizeMetadata(row,profile);
  assert.equal(createHash("sha256").update(source).digest("hex"),row.sha256,path);
  verifyResizeHelpers(row,harness,!["iteratorStable","iteratorLocate","iteratorSearch","iteratorFloat","iteratorAt"].includes(profile));
  return ctx => {
    const roster = constructors(ctx,path);
    if (profile === "iteratorResizeSlice") return observeSlice(ctx,path,roster);
    if (profile === "iteratorSavedSlice") return observeSaved(ctx,path,roster);
    if (profile === "iteratorResizeEdit") return observeEdit(ctx,path,roster);
    if (profile === "iteratorFillResize") return observeFill(ctx,path,roster);
    if (profile === "iteratorAt") return observeAt(ctx,path,roster);
    if (profile === "iteratorFloat")
      return observeFloats(ctx,path,roster,Array.from(new Script("floatCtors").runInContext(ctx)));
    if (profile === "iteratorSearch") return observeSearch(ctx,path,roster);
    if (stable.has(path.slice(root.length))) return observeStable(ctx,path,roster);
    if (profile === "iteratorResizeCallback") return observeCallbacks(ctx,path,roster);
    if (profile === "iteratorRegrow") return observeRegrow(ctx,path,roster);
    return observeResize(ctx,path,roster);
  };
}

// The uninstrumented run always executes first. In a fresh second realm,
// observe the specific iterator inside TestIterationAndResize. A TypeError
// from reading expected.length when expected is null cannot satisfy this check.
function observeResize(ctx,path,roster) {
  const kind = path.slice(root.length).split("/")[0];
  const grow = path.includes("-grow-");
  const iteratorProto = new Script("Object.getPrototypeOf([][Symbol.iterator]())").runInContext(ctx);
  const fresh = new Set();
  let calls = 0, typeErrors = 0;
  ctx.TestIterationAndResize = new Proxy(ctx.TestIterationAndResize,{
    apply(fn,self,args) {
      const [iterator,expected,buffer,trigger,bytes] = args;
      assert.equal(args.length,5,path);
      const position = Math.floor(calls / roster.length);
      assert.ok(position < 4,path);
      const C = roster[calls++ % roster.length];
      const width = C.BYTES_PER_ELEMENT;
      const offset = 2 * (position % 2);
      const fixed = position < 2;
      const throws = !grow && fixed;
      const size = grow ? 6 : 3;
      assert.equal(trigger,!grow && position === 1 && kind === "entries" ? 1 : 2,path);
      assert.equal(expected === null,throws,path);
      assert.equal(bytes,size * width,path);
      assert.deepEqual([buffer.byteLength,buffer.maxByteLength],[4 * width,8 * width],path);
      assert.equal(Object.getPrototypeOf(iterator),iteratorProto,path);
      assert.equal(iterator.next,iteratorProto.next,path);
      assert.equal(fresh.has(buffer),false,path);
      fresh.add(buffer);
      const initial = 4 - offset;
      const count = throws ? trigger : fixed ? initial : Math.max(trigger,size - offset);
      let seen = 0, ended = false, failure;
      Object.defineProperty(iterator,"next",{configurable:true,value:new Proxy(iterator.next,{
        apply(next,receiver,values) {
          assert.equal(receiver,iterator,path);
          assert.equal(values.length,0,path);
          assert.equal(ended,false,path);
          assert.equal(buffer.byteLength,(seen < trigger ? 4 : size) * width,path);
          let result;
          try {
            result = Reflect.apply(next,receiver,values);
          } catch (err) {
            assert.ok(throws && seen === count,path);
            assert.equal(err.constructor,ctx.TypeError,path);
            failure = err;
            ended = true;
            throw err;
          }
          if (seen === count) {
            assert.ok(!throws && result.done === true,path);
            assert.equal(result.value,undefined,path);
            ended = true;
          } else {
            assert.equal(result.done,false,path);
            const n = seen < initial ? 2 * (offset + seen) : 0;
            const value = C.name.includes("Big") ? BigInt(n) : n;
            if (kind === "entries") {
              assert.ok(Array.isArray(result.value),path);
              assert.deepEqual([...result.value],[seen,value],path);
            } else assert.equal(result.value,kind === "keys" ? seen : value,path);
            seen++;
          }
          return result;
        }
      })});
      try {
        const result = Reflect.apply(fn,self,args);
        assert.ok(ended && !throws,path);
        return result;
      } catch (err) {
        assert.ok(throws && ended && failure === err,path);
        typeErrors++;
        throw err;
      } finally {
        delete iterator.next;
      }
    }
  });
  return () => {
    assert.equal(calls,4 * roster.length,path);
    assert.equal(typeErrors,grow ? 0 : 2 * roster.length,path);
  };
}

function observeRegrow(ctx,path,roster) {
  const buffers = new Set();
  const trace = [];
  const proto = ctx.ArrayBuffer.prototype;
  proto.resize = new Proxy(proto.resize,{
    apply(fn,self,args) {
      const index = Math.floor(trace.length / 4);
      const step = trace.length % 4;
      assert.ok(index < roster.length,path);
      const width = roster[index].BYTES_PER_ELEMENT;
      if (step === 0) {
        assert.equal(buffers.has(self),false,path);
        buffers.add(self);
      } else assert.equal(self,trace.at(-1),path);
      assert.equal(self.byteLength,[4,3,1,0][step] * width,path);
      assert.equal(self.maxByteLength,8 * width,path);
      assert.deepEqual([...args],[[3,1,0,6][step] * width],path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(self.byteLength,args[0],path);
      trace.push(self);
      return result;
    }
  });
  return () => {
    assert.equal(trace.length,4 * roster.length,path);
    assert.equal(buffers.size,roster.length,path);
  };
}
