// Run a small set of fixed feature probes in disposable processes. These
// describe the development environment only. They cannot produce a receipt.
import { localeProbeCapabilities } from "./intl-locale-probe.mjs";
import { concatStepCapabilities } from "./iterator-concat.mjs";
import { regExpPairCapabilities } from "./regexp-pair-edition.mjs";
import { regExpSetFoldCapabilities as foldedSets } from "./regexp-set-fold.mjs";
import { spawnSync } from "node:child_process";

function usingConstantCapabilities() {
  const results = [];
  for (const mode of ["sloppy","strict"]) {
    for (const head of ["const","using","await using"]) {
      for (const instrument of [false,true]) {
        const ctx = createContext({},{
          microtaskMode:"afterEvaluate",codeGeneration:{strings:false,wasm:false}
        });
        const script = new Script(`
          ${mode === "strict" ? '"use strict";' : ''}
          const log = [];
          const result = {log};
          ${instrument ? `
          const iter = Object.getPrototypeOf([][Symbol.iterator]());
          Object.defineProperty(iter,"return",{ configurable:true,get() {
            log.push("close");
            return undefined;
          }});
          ` : ""}
          (async function(){
            for (${head} item of [null]) {
              Promise.resolve().then(()=>log.push("checkpoint"));
              const replacement = {[Symbol.dispose](){log.push("replacement.disposed")}};
              log.push("enter");
              try {
                item = replacement;
                log.push(item === replacement ? "written" : "ignored");
              } catch (e) {
                log.push("write:" + e.constructor.name);
                throw e;
              }
            }
            log.push("finished");
          })().then(
            x => { result.fulfilled = x === undefined; log.push("fulfilled") },
            e => { result.rejected = {name:e.constructor.name,message:e.message}; log.push("rejected") }
          );
          log.push("returned");
          result;
        `,{filename:"immutable-resource-probe.js"});
        const observed = script.runInContext(ctx,{timeout:1000});
        results.push({mode,head,instrument,...JSON.parse(JSON.stringify(observed))});
      }
    }
  }
  for (const mode of ["sloppy","strict"]) {
    for (const head of ["const","using","await using"]) {
      const ctx = createContext({},{
        microtaskMode:"afterEvaluate",codeGeneration:{strings:false,wasm:false}
      });
      const probe = new Script(`
        ${mode === "strict" ? '"use strict";' : ''}
        const log = [];
        const result = {log,iterations:0};
        (async function() {
          for (${head} item = null; item === null;
              item = {[Symbol.dispose]() { log.push("replacement.disposed") }}) {
            // Re-enter only to witness a no-op update. Never reach the update twice.
            if (++result.iterations > 1) {
              log.push("ignored");
              break;
            }
            Promise.resolve().then(()=>log.push("checkpoint"));
            log.push("enter");
          }
          log.push("finished");
        })().then(
          x => { result.fulfilled = x === undefined; log.push("fulfilled") },
          e => { result.rejected = {name:e.constructor.name,message:e.message}; log.push("rejected") }
        );
        log.push("returned");
        result;
      `,{filename:"immutable-update-probe.js"});
      const observed = probe.runInContext(ctx,{timeout:1000});
      results.push({mode,head,update:true,...JSON.parse(JSON.stringify(observed))});
    }
  }
  return results;
}
// Unicode 17 added members to all three properties. Use an anchored
// single match so a ZWJ sequence cannot pass as separate emoji.
function bufferBoundaries() {
  const observations = [];
  for (const mode of ["u","v"]) {
    for (const [pattern,input] of [["\\Aq\\Z","q\n"],["q\\z","q"],["\\Aq","q"],["q\\Z","q"],["q\\z","q\n"]]) {
      try {
        const re = new RegExp(pattern,mode);
        observations.push({mode,pattern,input,value:re.test(input)});
      } catch (error) {
        observations.push({mode,pattern,input,error:error.name,message:error.message});
      }
    }
  }
  return observations;
}

function temporalGregorian() {
  if (typeof Temporal === "undefined") return null;
  const results = [];
  for (const [name,args] of [
    ["PlainDate",[2001,1,1,"gregory"]],
    ["PlainYearMonth",[0,3,"gregory",1]],
    ["ZonedDateTime",[0n,"UTC","gregory"]],
    ["ZonedDateTime",[0n,"Europe/Madrid","gregory"]],
    ["ZonedDateTime",[0n,"America/Los_Angeles"]]
  ]) {
    try {
      const obj = new Temporal[name](...args);
      const {calendarId,era,eraYear,timeZoneId,offset,offsetNanoseconds} = obj;
      results.push({name,calendarId,era,eraYear,timeZoneId,offset,offsetNanoseconds});
    } catch (error) {
      results.push({name,error:error.name,message:error.message});
    }
  }
  return results;
}

function emojiProperties() {
  const basic = String.fromCodePoint(0x1FAEA);
  const modifier = String.fromCodePoint(0x1F46F,0x1F3FB);
  const zwj = String.fromCodePoint(0x1F468,0x1F3FB,0x200D,0x1F430,0x200D,0x1F468,0x1F3FC);
  return {
    basic:/^\p{Basic_Emoji}$/v.test(basic),
    modifier:/^\p{RGI_Emoji_Modifier_Sequence}$/v.test(modifier),
    zwj:/^\p{RGI_Emoji_ZWJ_Sequence}$/v.test(zwj),
    combined:[basic,modifier,zwj].map(s=>/^\p{RGI_Emoji}$/v.test(s)),
  };
}

const source = `
  const { Script, SourceTextModule, constants, createContext } = require("node:vm");
  const usingWrites = (${usingConstantCapabilities.toString()})();
  const context = createContext(constants.DONT_CONTEXTIFY);
  function parses(source) {
    try { new SourceTextModule(source, { context }); return true; }
    catch (error) {
      if (error.name !== "SyntaxError") throw error;
      return false;
    }
  }
  const temporal = new Script('typeof Temporal !== "object" ? null : Object.getOwnPropertyNames(Temporal)').runInContext(context);
  function fresh(external) {
    const values = new Set();
    for (let i=0; i<2; i++) {
      const ctx = createContext(constants.DONT_CONTEXTIFY);
      if (external) void ctx.Temporal;
      const refs = new Script("[Temporal, Temporal.Duration, Temporal.Duration.compare]").runInContext(ctx);
      for (const ref of refs) values.add(ref);
    }
    return values.size === 6;
  }
  // A calendar listed by Intl can still be unavailable to Temporal.
  // Check the two argument paths independently of supportedValuesOf.
  const calendarPaths = new Script(\`(() => {
    if (typeof Temporal !== "object") return null;
    const families = ["PlainDate","PlainDateTime","PlainMonthDay","PlainYearMonth","ZonedDateTime"];
    return ["islamic","islamic-rgsa"].map(calendar => {
      const inputs = families.map(name => {
        const zone = name === "ZonedDateTime";
        const fields = {year:1500,month:1,day:1,calendar};
        if (zone && calendar === "islamic-rgsa") fields.timeZone="UTC";
        if (name === "PlainMonthDay" && calendar === "islamic-rgsa") delete fields.year;
        if (name === "PlainYearMonth" && calendar === "islamic-rgsa") delete fields.day;
        const date = "1500-01-01" + (zone ? "T00:00:00Z[UTC]" : "");
        return [name,...[fields,date+"[u-ca="+calendar+"]"].map(arg => {
          try { return Temporal[name].from(arg).calendarId; }
          catch (e) { return e.constructor.name; }
        })];
      });
      return {calendar,inputs};
    });
  })()\`).runInContext(context);
  const temporalIsolation = temporal && { hostFirst:fresh(true), scriptFirst:fresh(false) };
  const iterator = new Script(\`
    typeof Iterator !== "function" ? null : {
      asyncDispose:(() => {
        const generator = (async function*() {}).prototype;
        const proto = Object.getPrototypeOf(Object.getPrototypeOf(generator));
        if (typeof Symbol.asyncDispose !== "symbol") return null;
        const d = Object.getOwnPropertyDescriptor(proto,Symbol.asyncDispose);
        if (!d || typeof d.value !== "function") return null;
        const calls = [];
        const value = Object.create(proto);
        value.return = async function(...args) {
          calls.push({ receiver:this === value, count:args.length, undefined:args[0] === undefined });
          return { done:true };
        };
        const disposal = d.value.call(value);
        return { calls, promise:disposal instanceof Promise,
          name:d.value.name, length:d.value.length, writable:d.writable,
          configurable:d.configurable, enumerable:d.enumerable };
      })(),
      concatStep:(${concatStepCapabilities.toString()})(),
      arrayReentry:["keys","values","entries"].map(method => {
        const events = [];
        const target = {
          0:"zero", 1:"one",
          get length() {
            if (!events.length) {
              events.push("length");
              events.push(iter.next().value);
            }
            return 2;
          }
        };
        const iter = Array.prototype[method].call(target);
        try {
          events.push(iter.next().value);
          events.push(iter.next().value);
          return { method, outcome:"normal", events };
        } catch (e) { return { method, outcome:e.name, events }; }
      }),
      dispose:(() => {
        const key = Symbol.dispose;
        if (typeof key !== "symbol") return { symbol:false, callable:false };
        const descriptor = Object.getOwnPropertyDescriptor(Iterator.prototype,key);
        const value = descriptor?.value;
        if (typeof value !== "function") return { symbol:true, callable:false };
        const calls = [];
        const receiver = {
          get return() {
            calls.push("get");
            return function (...args) {
              calls.push({ receiver:this === receiver, count:args.length });
              return 42;
            };
          }
        };
        let outcome;
        try { outcome = typeof value.call(receiver); }
        catch (error) { outcome = error.name; }
        const { writable, enumerable, configurable } = descriptor;
        return { symbol:true, callable:true, name:value.name, length:value.length, writable,
          enumerable, configurable, calls, outcome };
      })(),
      limits:["drop","take"].flatMap(method => [Number.MAX_SAFE_INTEGER,2**53,Infinity].map(limit => {
        const events = [];
        const receiver = {
          get next() { events.push("get next"); return () => { events.push("next"); return { done:true }; }; },
          return() { events.push("return"); return { done:true }; }
        };
        let outcome;
        try {
          Iterator.prototype[method].call(receiver, { valueOf() { events.push("valueOf"); return limit; } });
          outcome = "normal";
        } catch (error) { outcome = error.name; }
        return { method, limit:String(limit), outcome, events };
      })),
      constructor:Object.getOwnPropertyNames(Iterator).filter(k => typeof Object.getOwnPropertyDescriptor(Iterator,k).value === "function"),
      methods:Object.getOwnPropertyNames(Iterator.prototype).filter(k =>
        typeof Object.getOwnPropertyDescriptor(Iterator.prototype,k).value === "function")
    }
  \`).runInContext(context);
  // A species constructor can return storage overlapping the source.
  // Under forward copying the first read propagates through the overlap.
  const overlappingSlice = new Script(\`
    (() => {
      const answers = {};
      for (const C of [Int8Array,Uint8Array,Uint8ClampedArray,Int16Array,Uint16Array,
        Int32Array,Uint32Array,globalThis.Float16Array,Float32Array,Float64Array,
        BigInt64Array,BigUint64Array].filter(Boolean)) {
        for (const Buffer of [ArrayBuffer,SharedArrayBuffer]) for (const maximum of [false,true]) {
          const size = 6 * C.BYTES_PER_ELEMENT;
          const buffer = new Buffer(size,maximum ? {maxByteLength:2*size} : undefined);
          const a = new C(buffer);
          const big = C === BigInt64Array || C === BigUint64Array;
          a.set([11,22,33,44,55,66].map(big ? BigInt : Number));
          a.constructor = {[Symbol.species]:function () { return new C(buffer,2*C.BYTES_PER_ELEMENT); }};
          const result = a.slice(1,4);
          const key = Array.from(result).join();
          (answers[key] ??= []).push([C.name,Buffer.name,maximum]);
        }
      }
      return answers;
    })()
  \`).runInContext(context,{timeout:1000});
  const substitutions = new Script(\`
    (() => {
      function run(groups) {
        const reads = [];
        const rx = /u/;
        rx.exec = () => ({index:0,0:"x",length:1,groups});
        const replace = s => rx[Symbol.replace]("xy",s);
        const direct = [groups.length,groups[2]];
        const paired = replace("$<length>$<2>");
        const numeric = replace("$<2>");
        const result = new Proxy(Object(groups),{
          get(target,p,receiver) {
            reads.push(p);
            return Reflect.get(target,p,receiver);
          }
        });
        rx.exec = () => ({index:0,0:"x",length:1,groups:result});
        return {direct,paired,numeric,throughProxy:replace("$<length>$<2>"),reads};
      }
      return {primitive:run("xyz"),boxed:run(Object("xyz")),ordinary:run({length:3,2:"z"})};
    })()
  \`).runInContext(context,{timeout:1000});
  const regExpSets = new Script(${JSON.stringify("(" + foldedSets.toString() + ")()")})
    .runInContext(context,{timeout:1000});
  const regExpPairs = new Script(${JSON.stringify("(" + regExpPairCapabilities.toString() + ")()")})
    .runInContext(context,{timeout:1000});
  function argumentProbe(access) {
    const ctx = createContext(constants.DONT_CONTEXTIFY);
    const run = code => new Script(code).runInContext(ctx,{timeout:1000});
    const local = run("Array.prototype.values");
    run("var saved; function getArgs(x=saved=arguments){function arguments(){}} getArgs()");
    const foreign = () => Object.getOwnPropertyDescriptor(ctx.saved,Symbol.iterator).value;
    const own = () => run("Object.getOwnPropertyDescriptor(saved, Symbol.iterator).value");
    const iterator = access === "host" ? foreign() : own();
    return {
      access, local: iterator === local, host: iterator === Array.prototype.values,
      localFunction: Object.getPrototypeOf(iterator) === run("Function.prototype"),
      inContext: run("saved[Symbol.iterator] === Array.prototype.values"),
      stable: iterator === foreign() && iterator === own(),
    };
  }
  const argumentIterators = ["script","host"].map(argumentProbe);
  const localeProperties = new Script(\`
    ["caseFirst","numeric","variants","firstDayOfWeek"].map(name => {
      const d = Object.getOwnPropertyDescriptor(Intl.Locale.prototype,name);
      if (!d) return {name,present:false};
      let brandError = false;
      try { Reflect.apply(d.get,{},[]); } catch (e) { brandError = e instanceof TypeError; }
      return {name,present:true,get:d.get.name,arity:d.get.length,set:d.set !== undefined,
        enumerable:d.enumerable, configurable:d.configurable, brandError};
    })
  \`).runInContext(context);
  const aliasSpellings = new Script(\`["und-u-tz-est","und-u-rg-lud","und-LU-u-sd-lud","und-u-ka-yes"]
    .map(id => {
      try { return [id,Intl.getCanonicalLocales(id)[0],new Intl.Locale(id).toString()]; }
      catch (e) { return [id,e.constructor.name]; }
    })\`).runInContext(context);
  const localeInfo = new Script(\`
    ["getCalendars","getHourCycles","getWeekInfo","getTextInfo","getCollations","getNumberingSystems","getTimeZones"].map(name => {
      const d = Object.getOwnPropertyDescriptor(Intl.Locale.prototype,name);
      if (!d || typeof d.value !== "function") return {name,present:false};
      let brandError = false;
      try { Reflect.apply(d.value,{},[]); } catch (e) { brandError = e instanceof TypeError; }
      const examples = ["en","en-US","en-GB","en-US-u-rg-gbzzzz","en-US-u-sd-gbeng","en-u-sd-gbeng",
        "en-u-rg-uszzzz-sd-gbeng","ja-JP","ar-EG"].map(tag => {
        try {
          const value = Reflect.apply(d.value,new Intl.Locale(tag),[]);
          return value === undefined ? {tag,missing:true} : {tag,value};
        } catch (e) { return {tag,error:e.name}; }
      });
      return {name,present:true,arity:d.value.length,writable:d.writable,enumerable:d.enumerable,
        configurable:d.configurable,brandError,examples};
    })
  \`).runInContext(context);
  const calendars = new Script('typeof Intl === "object" && typeof Intl.supportedValuesOf === "function" ? Intl.supportedValuesOf("calendar") : null')
    .runInContext(context);
  function abstractSource() {
    try {
      return new Script(\`(() => {
        const A = Object.getPrototypeOf(WebAssembly.Module), P = A.prototype;
        const tag = Object.getOwnPropertyDescriptor(P, Symbol.toStringTag)?.get;
        const shape = (o,k) => {
          const d = Object.getOwnPropertyDescriptor(o,k);
          return d && [d.writable ?? null, d.enumerable, d.configurable, typeof d.get, typeof d.set];
        };
        let error;
        try { new A(); } catch (e) { error = e instanceof TypeError; }
        return { name:A.name, length:A.length, functions:Object.getPrototypeOf(A) === Function.prototype,
          ordinary:Object.getPrototypeOf(P) === Object.prototype, constructor:P.constructor === A,
          prototype:Object.getPrototypeOf(WebAssembly.Module.prototype) === P,
          error, global:Object.hasOwn(globalThis, "AbstractModuleSource"),
          descriptors:[shape(A,"name"), shape(A,"length"), shape(A,"prototype"), shape(P,"constructor"), shape(P,Symbol.toStringTag)],
          named:tag?.name, blank:tag && [262,P].every(x => tag.call(x) === undefined),
        };
      })()\`).runInContext(context,{timeout:1000});
    } catch (error) { return {error:error.name}; }
  }
  async function sourceGraph() {
    const sources = new Map([
      ["./root", "import {mod} from './bridge'; export {mod}"],
      ["./left", "import source mod from '<module source>'; export {mod}"],
      ["./right", "import source mod from '<module source>'; export {mod}"],
      ["./bridge", "export * from './left'; export * from './right'"],
      ["./leaf", "export const n=31"],
      ["./indirect", "import source data from './leaf'"],
      ["./unused", "import source name from '<do not resolve>'"],
    ]);
    const events = [], result = {events};
    const hook = require('node:module').registerHooks({
      resolve(name,c) {
        events.push([name,c.parentURL?.split('/').at(-1)]);
        if(name==='<module source>')return {url:"data:application/wasm;base64,AGFzbQEAAAA=#graph",shortCircuit:true};
        if(name==='<do not resolve>')throw new Error('intentional refusal');
        if(!sources.has(name))throw new Error('invalid request');
        return {url:"js-lean://cases/"+name.slice(2),shortCircuit:true};
      },
      load(url,c,next) {
        events.push(['load',url]);
        if(url.startsWith('data:'))return next(url,c);
        const text = sources.get('./'+url.split('/').at(-1));
        if(text===undefined) throw new Error('bad input');
        return {format:'module',source:text,shortCircuit:true};
      }
    });
    const load = s=>new Script(s,{importModuleDynamically:constants.USE_MAIN_CONTEXT_DEFAULT_LOADER}).runInThisContext({timeout:1000});
    try {
      for(const [k,e] of [['read',"import('./root')"],['star',"import('./bridge')"],['one',"import('./left')"],['host',"import.source('<module source>')"],['direct',"import.source('./leaf')"],['indirect',"import('./indirect')"],['bad',"import('./unused')"]]){
        try {
          const x=await load(e);
          const a=k==='host'?x:x.mod;
          const C=Object.getPrototypeOf(WebAssembly.Module);
          result[k]={keys:Object.keys(x),type:typeof a,brand:a instanceof C,base:a&&Object.getPrototypeOf(Object.getPrototypeOf(a))===C.prototype};
        } catch (err) {result[k]={name:err.name,code:err.code,msg:err.message.slice(0,128),syntax:err instanceof SyntaxError}}
      }
    } finally {hook.deregister()}
    return result;
  }
  async function sourceObject() {
    const trace = [], values = [];
    const { registerHooks } = require("node:module");
    if (!registerHooks) return { hooks:false };
    const hook = registerHooks({ resolve(name, attributes) {
      trace.push([name,Reflect.ownKeys(attributes.importAttributes || {})]);
      if (name !== "<module source>") throw Error("unexpected source request");
      return { shortCircuit:true, url:"data:application/wasm;base64,AGFzbQEAAAA=" };
    }});
    try {
      for (let i=0; i<2; i++) {
        const script = new Script("import.source('<module source>')", {
          importModuleDynamically:constants.USE_MAIN_CONTEXT_DEFAULT_LOADER,
        });
        const promise = script.runInContext(context,{timeout:1000});
        const value = await promise;
        values.push({
          local:promise instanceof context.Promise, wasm:value instanceof WebAssembly.Module,
          tag:Object.prototype.toString.call(value), imports:WebAssembly.Module.imports(value).length,
          exports:WebAssembly.Module.exports(value).length,
        });
      }
    } catch (error) {
      return {trace,values,error:{name:error.name,code:error.code,message:error.message.slice(0,160)}};
    } finally { hook.deregister(); }
    return {trace,values};
  }
  async function importCalls(selector) {
    const source = 'import.' + selector + '("data:text/javascript,export%20%7B%7D")';
    const phases = [];
    const marker = {};
    const result = { phases };
    try {
      const script = new Script(source, { importModuleDynamically(name, referrer, attributes, phase) {
        phases.push({name,phase,keys:Object.keys(attributes)});
        throw marker;
      }});
      result.syntax = true;
      try { await script.runInContext(context); result.refused = false; }
      catch (error) { result.refused = error === marker; }
    } catch (error) {
      if (error.name !== "SyntaxError") throw error;
      return { syntax:false };
    }
    try {
      const native = new Script(source, { importModuleDynamically:constants.USE_MAIN_CONTEXT_DEFAULT_LOADER });
      await native.runInContext(context);
      result.native = "normal";
    } catch (error) {
      result.native = { name:error.name, code:error.code, message:error.message.slice(0,168) };
    }
    return result;
  }
  (async () => {
    const calls = { source:await importCalls("source"), defer:await importCalls("defer"), wasm:await sourceObject(), abstract:abstractSource(), graph:await sourceGraph() };
    console.log(JSON.stringify({
    usingWrites,
    localeProbe:(${localeProbeCapabilities.toString()})(),
    bufferBoundaries:(${bufferBoundaries.toString()})(),
    temporalGregorian:(${temporalGregorian.toString()})(),
    pluralMath:new Script(\`(() => {
      const plain = new Intl.PluralRules("en");
      const ceil = new Intl.PluralRules("en",{roundingMode:"ceil",maximumFractionDigits:0});
      function observe(fn) {
        try { return {value:fn()}; }
        catch (error) { return {error:error.name,message:error.message}; }
      }
      return {
        bigint:observe(() => plain.select(1n)),
        range:observe(() => plain.selectRange(1n,2n)),
        decimal:observe(() => ceil.select("1.0000000000000001")),
        number:observe(() => ceil.select(1.0000000000000001)),
        decimalRange:observe(() => ceil.selectRange("0.9999999999999999","1.0000000000000001")),
        resolved:ceil.resolvedOptions()
      };
    })()\`).runInContext(context),
    legacySetterText:new Script(\`["$1","lastMatch","lastParen","leftContext","rightContext"].map(key => {
      const desc = Object.getOwnPropertyDescriptor(RegExp,key);
      return {key, source:desc && typeof desc.set === "function" ? String(desc.set) : null};
    })\`).runInContext(context),
    intlOptionGetters:new Script(\`[
      ["Locale","variants"],["PluralRules","notation"],["PluralRules","compactDisplay"]
    ].map(([family,key]) => {
      const marker = {};
      let calls = 0;
      try {
        new Intl[family]("en",{get [key](){ calls++; throw marker; }});
        return {family,key,calls,completion:"normal"};
      } catch (error) {
        return {family,key,calls,completion:error === marker ? "marker" : "other"};
      }
    })\`).runInContext(context),
    keyedPromises:new Script(\`["allKeyed","allSettledKeyed","try","withResolvers"].map(name => {
      const value = Promise[name];
      return { name, type:typeof value, length:value && value.length };
    })\`).runInContext(context),
    sumPrecise: new Script('typeof Math.sumPrecise === "function" ? {name: Math.sumPrecise.name, length: Math.sumPrecise.length, exact: Math.sumPrecise([1e20,1,-1e20]) === 1} : null').runInContext(context),
    errors: new Script(\`(() => {
      const d = Object.getOwnPropertyDescriptor(Error.prototype,"stack");
      const own = Object.getOwnPropertyDescriptor(new Error(),"stack");
      const shape = x => x ? { getter:typeof x.get, setter:typeof x.set, data:"value" in x,
        enumerable:x.enumerable,configurable:x.configurable } : null;
      return { isError:typeof Error.isError, suppressed:typeof SuppressedError,
        stack:shape(d), ownStack:shape(own) };
    })()\`).runInContext(context),
    unicode:process.versions.unicode, emoji17:(${emojiProperties.toString()})(),
    calls, temporalIsolation, calendarPaths, overlappingSlice, iterator, substitutions, regExpPairs, regExpSets, argumentIterators, localeProperties, localeInfo, aliasSpellings, calendars, node: process.versions.node, v8: process.versions.v8, temporal, module: parses("export {};"),
    deferred: parses('import defer * as ns from "./dep.js";'),
    source: parses('import source value from "./dep.js";')
    }));
  })().catch(error => { console.error(error); process.exitCode = 1; });
`;

// Run a fixed expression only. A context that prohibits dynamic strings
// can have a different result from an ordinary Script context.
function shadowCapabilities(flags, executable) {
  const variants = [[], ...flags.filter(f => /^--(?:harmony|js)-shadow-realm$/.test(f)).map(f => [f])];
  const script = `
    const { Script, createContext, constants } = require("node:vm");
    const read = new Script(\`(() => {
      const result = { type:typeof ShadowRealm };
      if (result.type === 'function') {
        result.importValue = typeof ShadowRealm.prototype.importValue;
        try {
          const r = new ShadowRealm();
          result.value = r.evaluate("42");
          const wrapped = r.evaluate("(x) => x + 1");
          result.wrapped = wrapped(5);
          const marker = {};
          const order = [];
          const specifier = { toString() { order.push("specifier"); return ""; } };
          const name = { toString() { order.push("name"); throw marker; } };
          try {
            const unexpected = r.importValue(specifier, name);
            if (unexpected instanceof Promise) unexpected.catch(() => {});
            result.nameCheck = { order, outcome:"returned" };
          } catch (e) {
            result.nameCheck = { order, outcome:e === marker ? "marker" :
              e.constructor === TypeError ? "TypeError" : "other" };
          }
        } catch (err) {
          result.error = { name:err.name, message:String(err.message).slice(0,160) };
        }
      }
      return result;
    })()\`);
    const vm = [false, true].map(strings => {
      const context = createContext(constants.DONT_CONTEXTIFY, { codeGeneration:{strings, wasm:false} });
      return { strings, ...read.runInContext(context, {timeout:1000}) };
    });
    console.log(JSON.stringify({ host:typeof ShadowRealm, vm }));
  `;
  return variants.map(args => {
    const child = spawnSync(executable, [...args, "-e", script], {encoding:"utf8",timeout:5000});
    if (child.error) throw child.error;
    if (child.status !== 0) return {args,error:child.stderr.slice(0,160),signal:child.signal};
    return {args,...JSON.parse(child.stdout)};
  });
}

// Run the fixed-source Annex B probes under each engine itself. The
// observations describe its features and are separate from Script results.
function legacyAccess(flags, executable) {
  const module = new URL("./regexp-legacy-access.mjs", import.meta.url).href;
  const run = `
    import { observeRegExpLegacyAccess, regExpLegacyAccessPaths,
      regExpLegacyAccessStatus } from ${JSON.stringify(module)};
    const report = observeRegExpLegacyAccess();
    const status = Object.fromEntries(regExpLegacyAccessPaths.map(path =>
      [path,regExpLegacyAccessStatus(report,path)]));
    process.stdout.write(JSON.stringify({...report,status}));
  `;
  const child = spawnSync(executable, [...flags,"--input-type=module","-e",run],
    { encoding:"utf8", timeout:15_000 });
  if (child.error) throw child.error;
  if (child.status !== 0) throw new Error("RegExp probe failed " + child.stderr.trim().slice(0,500));
  return JSON.parse(child.stdout);
}

function probe(flags, executable = process.execPath) {
  const child = spawnSync(executable, [...flags, "--experimental-vm-modules", "-e", source],
    { encoding: "utf8", timeout: 10_000 });
  if (child.error) throw child.error;
  if (child.status !== 0) return { flags, error: child.stderr.trim().slice(0,256), signal: child.signal };
  const options = spawnSync(executable,["--v8-options"],{ encoding:"utf8", timeout:10_000 });
  if (options.error) throw options.error;
  if (options.status !== 0) throw new Error("Could not list V8 options");
  const featureFlags = options.stdout.split("\n")
    .filter(line => /^\s*--(?:harmony|js)-.*(?:error|stack|promise|keyed|shadow-realm)/i.test(line))
    .map(line => line.trim().split(/\s+/)[0]);
  const errorFlags = featureFlags.filter(flag => /error|stack/i.test(flag));
  const shadowRealms = shadowCapabilities(featureFlags, executable);
  const regExpLegacyAccess = legacyAccess(flags, executable);
  return { flags, errorFlags, featureFlags, shadowRealms, regExpLegacyAccess, ...JSON.parse(child.stdout) };
}

export function capabilities() {
  const standard = probe([]);
  if (standard.module !== true) throw new Error("Missing SourceTextModule in the standard environment");
  const alternatives = [];
  if (process.env.TEST262_TEMPORAL_NODE) alternatives.push(probe([],process.env.TEST262_TEMPORAL_NODE));
  return { schema: "js-lean.capabilities/1", node: process.versions.node, v8: process.versions.v8,
    standard, alternatives };
}
