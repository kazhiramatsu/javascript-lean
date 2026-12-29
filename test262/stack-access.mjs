// TC39 Error Stack Accessor, Stage 3 draft 21 May 2026.
// Validate the exact disagreement with this proposal. A completed program,
// a different exception, or a different failure site is a new result.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext, factoryHost } from "./realm.mjs";
import { sha256 } from "./inventory.mjs";

const helpers = {
  "assert.js": "206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48",
  "sta.js": "1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35",
  "nativeErrors.js": "601b5841cc3df18b72c3b5ce35c4d737acb3843c733b786991461ec5a6184508",
  "isConstructor.js": "68e1a3e4565a8d33ea7fc918627fbbf446bcf14d7a939777616b2b545a5e7d32",
  "proxyTrapsHelper.js": "0fb687804ab799e320c5dc4a0d4316162e6a14c286873405d881a151cb15787a",
  "propertyHelper.js": "e2c648048dd2e51b393f1a65391d7348e148ac3646b38f34ae169790f513692e"
};
const cases = new Map([
  ["test/built-ins/Error/prototype/stack/getter-not-a-constructor.js",{"sha256":"9dd387d70abd2facb094959507409e3b0ce4eb3b9a2fbbc0115759b6490be527","kind":"get","probes":2,"profile":"stackAccessGetCtor","features":["error-stack-accessor","Reflect.construct"],"harness":["assert.js","sta.js","isConstructor.js"]}],
  ["test/built-ins/Error/prototype/stack/getter-this-not-object.js",{"sha256":"bba757a77bb67002cf86071d2ea551f82a336cb5bda8d14e144b886348a2b838","kind":"get","probes":9,"profile":"stackAccessGet","features":["error-stack-accessor"],"harness":["assert.js","sta.js"]}],
  ["test/built-ins/Error/prototype/stack/setter-not-a-constructor.js",{"sha256":"ee3282caa6a3805a7ba8e3c80f8eaf1c19f5eada9d775f10def88b56e6396ea3","kind":"set","probes":2,"profile":"stackAccessSetCtor","features":["error-stack-accessor","Reflect.construct"],"harness":["assert.js","sta.js","isConstructor.js"]}],
  ["test/built-ins/Error/prototype/stack/setter-receiver-is-prototype.js",{"sha256":"1971669235df1762a8f569c877ce2e0449eda092ff874ee00ea32a9f02484faa","kind":"set","probes":7,"profile":"stackAccessSet","features":["error-stack-accessor"],"harness":["assert.js","sta.js"]}],
  ["test/built-ins/Error/prototype/stack/setter-this-not-object.js",{"sha256":"04a17ec3f31867db722c224607e2d93740cbab5073ded974a058f60525122452","kind":"set","probes":11,"profile":"stackAccessSet","features":["error-stack-accessor"],"harness":["assert.js","sta.js"]}],
  ["test/built-ins/Error/prototype/stack/instance-no-own-stack.js",{"sha256":"6e3561587c6919620d593b7e57041f41d8096f49c16f5549218e2ceae43f37a4","kind":"own","probes":41,"profile":"stackAccessOwn","features":["error-stack-accessor"],"harness":["assert.js","sta.js","nativeErrors.js"]}],
  ["test/built-ins/Error/prototype/stack/instance-not-enumerable.js",{"sha256":"dec2cd0c59748c9d42489b75d7824eff8a1d66c04b69a1cf3144fd60549302d3","kind":"names","probes":49,"profile":"stackAccessNames","features":["error-stack-accessor"],"harness":["assert.js","sta.js","nativeErrors.js"]}],
  ["test/built-ins/Error/prototype/stack/prop-desc.js",{"sha256":"46b553b544f20bac8d21a0571d8adc682f28b571d147280fc158254731dc50b4","kind":"property","probes":1,"profile":"stackAccessProperty","features":["error-stack-accessor"],"harness":["assert.js","sta.js","propertyHelper.js"]}],
  ["test/built-ins/Error/prototype/stack/getter-data-property-shadows.js",{"sha256":"4d5c55b8dee7c582a9245d0d6af85a6a69fd3deb0ce2a7e08668a93c58802479","kind":"get","probes":14,"profile":"stackAccessNative","features":["error-stack-accessor"],"harness":["assert.js","sta.js","nativeErrors.js"]}],
  ["test/built-ins/Error/prototype/stack/getter-error-as-prototype.js",{"sha256":"63fab4386037833bff1b37287b8b2ad25651bf5953ed6b193d9f387d7faf2161","kind":"get","probes":21,"profile":"stackAccessNative","features":["error-stack-accessor","__proto__"],"harness":["assert.js","sta.js","nativeErrors.js"]}],
  ["test/built-ins/Error/prototype/stack/getter-error-instance.js",{"sha256":"5214aced9ef3d5ee13b99ca6098e1a01cda705477a7ae01fd36a459284984c5c","kind":"get","probes":36,"profile":"stackAccessNative","features":["error-stack-accessor"],"harness":["assert.js","sta.js","nativeErrors.js"]}],
  ["test/built-ins/Error/prototype/stack/getter-error-prototype.js",{"sha256":"6d7da6c8752a79d369dffd2108d18a6fe9673ab85f8ec10c56e4af613a13250d","kind":"get","probes":10,"profile":"stackAccessNative","features":["error-stack-accessor"],"harness":["assert.js","sta.js","nativeErrors.js"]}],
  ["test/built-ins/Error/prototype/stack/getter-foreign-new-target.js",{"sha256":"574d3d267999b83037e2e40331e3f165cac776090358fd1ab4016adf4d92aa07","kind":"get","probes":21,"profile":"stackAccessNative","features":["error-stack-accessor","Reflect.construct"],"harness":["assert.js","sta.js","nativeErrors.js"]}],
  ["test/built-ins/Error/prototype/stack/getter-subclass.js",{"sha256":"c1147393e1f061634c8309a8d0f877f7d56c0e9f635f67f50abd0a1f7c573831","kind":"get","probes":14,"profile":"stackAccessNative","features":["error-stack-accessor","class"],"harness":["assert.js","sta.js","nativeErrors.js"]}],
  ["test/built-ins/Error/prototype/stack/getter-cross-realm.js",{"sha256":"b2241461c9df86beacaa9a831f2d9a6977901d5e440d0fa66879696049250636","kind":"get","probes":7,"profile":"stackAccessForeign","features":["error-stack-accessor","cross-realm"],"harness":["assert.js","sta.js"]}],
  ["test/built-ins/Error/prototype/stack/getter-no-error-data.js",{"sha256":"2121fae24c46b62f2c4a344216541b617a632d445d3e868b61952bf389c92fb8","kind":"get","probes":18,"profile":"stackAccessPlain","features":["error-stack-accessor"],"harness":["assert.js","sta.js"]}],
  ["test/built-ins/Error/prototype/stack/getter-receiver-is-proxy.js",{"sha256":"7c123da652d10d42aad01c61a169f7fadedd265583a95dfe5ea1cc2ea1dd4fc0","kind":"get","probes":4,"profile":"stackAccessProxy","features":["error-stack-accessor","Proxy","Reflect"],"harness":["assert.js","sta.js","proxyTrapsHelper.js"]}],
  ["test/built-ins/Error/prototype/stack/setter-no-argument.js",{"sha256":"1f3c62ab5dd7f76f0ccb6927e9a907670ecc5d0fe2ca9bedf5d33d37794f6b39","kind":"set","probes":7,"profile":"stackAccessGuard","features":["error-stack-accessor"],"harness":["assert.js","sta.js","nativeErrors.js"]}],
  ["test/built-ins/Error/prototype/stack/setter-non-extensible-receiver.js",{"sha256":"6a1a2dcce3594f930ff6fd464c91e3ea4882dac4e193e1d50fc5247dea81cec0","kind":"set","probes":66,"profile":"stackAccessGuard","features":["error-stack-accessor"],"harness":["assert.js","sta.js","nativeErrors.js"]}],
  ["test/built-ins/Error/prototype/stack/setter-non-string-value.js",{"sha256":"5c936dc4f732c6075f3daf34f3ddd5829871c6e70182228689d3d3624ed0ce49","kind":"set","probes":77,"profile":"stackAccessGuard","features":["error-stack-accessor"],"harness":["assert.js","sta.js","nativeErrors.js"]}],
  ["test/built-ins/Error/prototype/stack/setter-own-accessor.js",{"sha256":"457a08187469475f7555d476d7ccf032e87e20eaf6b99789267ec4a50e392e61","kind":"set","probes":14,"profile":"stackAccessGuard","features":["error-stack-accessor"],"harness":["assert.js","sta.js","nativeErrors.js"]}],
  ["test/built-ins/Error/prototype/stack/setter-empty-string.js",{"sha256":"a23d5ea6da60d14886ba2df1e43e7d7c005c65e8476a21a64ce187d038706c3f","kind":"set","probes":14,"profile":"stackAccessData","features":["error-stack-accessor"],"harness":["assert.js","sta.js","propertyHelper.js","nativeErrors.js"]}],
  ["test/built-ins/Error/prototype/stack/setter-existing-own-property.js",{"sha256":"df378d04635bdeb7e680c168cf463605b1bbcd1abbdc5962ff1f0e993ac1d9dc","kind":"set","probes":7,"profile":"stackAccessData","features":["error-stack-accessor"],"harness":["assert.js","sta.js","propertyHelper.js","nativeErrors.js"]}],
  ["test/built-ins/Error/prototype/stack/setter-non-error-receiver.js",{"sha256":"c5b9199473cb169f961705e5252bc4bf678be170cd618015e9190e3cbe155f01","kind":"set","probes":4,"profile":"stackAccessOther","features":["error-stack-accessor"],"harness":["assert.js","sta.js","propertyHelper.js"]}],
  ["test/built-ins/Error/prototype/stack/setter-non-writable-stack.js",{"sha256":"a9a11fa96f783197aa73d23f13d51e318fc825c68c15559ce5d7fd11b1efe051","kind":"set","probes":28,"profile":"stackAccessData","features":["error-stack-accessor"],"harness":["assert.js","sta.js","propertyHelper.js","nativeErrors.js"]}],
  ["test/built-ins/Error/prototype/stack/setter-receiver-is-null-proto.js",{"sha256":"e051fd295eb9e11eb64a8c4fe995f68427c7d1727b7c6a0d021f724ec13a915f","kind":"set","probes":1,"profile":"stackAccessOther","features":["error-stack-accessor","__proto__"],"harness":["assert.js","sta.js","propertyHelper.js"]}],
  ["test/built-ins/Error/prototype/stack/setter-cross-realm.js",{"sha256":"c5f285647e114e5a388b711308aac5afa26066a2984746353dc468e9e801c8d5","kind":"set","probes":8,"profile":"stackAccessBorrow","features":["error-stack-accessor","cross-realm"],"harness":["assert.js","sta.js","propertyHelper.js"]}],
  ["test/built-ins/Error/prototype/stack/setter-delete-round-trip.js",{"sha256":"7e51b9edb6d2663c2cfc252e9b7cf986516ade760e7930adee22c116d5acacb0","kind":"get","probes":63,"profile":"stackAccessDelete","features":["error-stack-accessor"],"harness":["assert.js","sta.js","nativeErrors.js"]}],
  ["test/built-ins/Error/prototype/stack/setter-via-assignment.js",{"sha256":"cc8d0fd5672ee0b400cb2d6966388f3162b59de0634ecb13a984664e5763f93d","kind":"get","probes":37,"profile":"stackAccessAssign","features":["error-stack-accessor"],"harness":["assert.js","sta.js","propertyHelper.js","nativeErrors.js"]}],
  ["test/built-ins/Error/prototype/stack/setter-creates-own-property.js",{"sha256":"7383bac5b7ca2c479a06362289ac51bb7c4437ec7cce052cde6e920a74e383a9","kind":"set","probes":28,"profile":"stackAccessTable","features":["error-stack-accessor"],"harness":["assert.js","sta.js","nativeErrors.js","propertyHelper.js"]}],
  ["test/built-ins/Error/prototype/stack/setter-receiver-is-other-prototype.js",{"sha256":"39f15f056c6d9f320f6de583522ae61c9e3a24437628aef7b905385345c48e54","kind":"set","probes":24,"profile":"stackAccessTable","features":["error-stack-accessor"],"harness":["assert.js","sta.js","nativeErrors.js","propertyHelper.js"]}],
  ["test/built-ins/Error/prototype/stack/setter-proxy-trap-rejects.js",{"sha256":"d46e27a20c59c0ce5e10d3cd4f01322ad587a3ed8344f5a718fa938abbe5d8f2","kind":"set","probes":2,"profile":"stackAccessFailure","features":["error-stack-accessor","Proxy"],"harness":["assert.js","sta.js"]}],
  ["test/built-ins/Error/prototype/stack/setter-proxy-trap-throws.js",{"sha256":"ecec4d21666b39f335bcc3b63535006d6ba0bf050ce055491b18e3a096924a2f","kind":"set","probes":3,"profile":"stackAccessFailure","features":["error-stack-accessor","Proxy"],"harness":["assert.js","sta.js"]}],
  ["test/built-ins/Error/prototype/stack/setter-proxy-wrapping-prototype.js",{"sha256":"6be477eff2739c6afe2fefe58362f9da98c1504d5fcbefeb95216b63af43f623","kind":"set","probes":6,"profile":"stackAccessAround","features":["error-stack-accessor","Proxy"],"harness":["assert.js","sta.js","proxyTrapsHelper.js"]}],
  ["test/built-ins/Error/prototype/stack/setter-receiver-is-proxy.js",{"sha256":"79315af5a71a55ab91c6d08d6fa5e723f06b527f08d3ab5b21dfe2a7429ebcbd","kind":"set","probes":16,"profile":"stackAccessPair","features":["error-stack-accessor","Proxy","Reflect"],"harness":["assert.js","sta.js","proxyTrapsHelper.js"]}],
]);

export const stackAccessProfile = path => cases.get(path)?.profile;
export const stackAccessPaths = profile => [...cases]
  .filter(([,item])=>profile===undefined||item.profile===profile)
  .map(([path])=>path).sort();

export function validateStackAccess(row,profile) {
  const path=row.path, spec=cases.get(path);
  assert.ok(spec,path);
  assert.equal(profile,spec.profile,path);
  assert.equal(row.sha256,spec.sha256,path);
  assert.deepEqual([row.phase,row.type,row.features,row.flags,row.includes,row.harness,row.modes],
    ["positive",null,spec.features,[],spec.harness.slice(2),spec.harness,["sloppy","strict"]],path);
}

export function stackAccessDiagnostic(profile) {
  assert.equal(typeof profile,"string");
  const paths=stackAccessPaths(profile);
  assert.ok(paths.length,profile);
  const kind=cases.get(paths[0]).kind;
  assert.ok(paths.every(path=>cases.get(path).kind===kind),profile);
  if (Object.hasOwn(testFailure,kind)) return ["Test262Error",testFailure[kind]];
  assert.ok(kind==="get"||kind==="set",profile);
  return ["TypeError","Cannot read properties of undefined (reading '"+kind+"')"];
}

function fresh(spec,harness) {
  const ctx=scriptContext({codeGeneration:{strings:false,wasm:false}});
  for (const name of spec.harness) {
    const text=harness.get(name);
    assert.equal(typeof text,"string",name);
    assert.equal(sha256(text),helpers[name],name);
    new Script(text,{filename:"harness/"+name}).runInContext(ctx,{timeout:1000});
  }
  return ctx;
}

function absent(ctx,path) {
  assert.equal(Object.getOwnPropertyDescriptor(ctx.Error.prototype,"stack"),undefined,path);
  assert.equal(Reflect.has(ctx.Error.prototype,"stack"),false,path);
  const instance=new ctx.Error();
  const d=Object.getOwnPropertyDescriptor(instance,"stack");
  assert.equal(Object.getPrototypeOf(instance),ctx.Error.prototype,path);
  assert.deepEqual([typeof d?.get,typeof d?.set,d?.enumerable,d?.configurable],
    ["function","function",false,true],path);
}

function wrap(holder,key,apply) {
  const d=Object.getOwnPropertyDescriptor(holder,key);
  assert.equal(typeof d?.value,"function");
  Object.defineProperty(holder,key,{...d,value:new Proxy(d.value,{apply})});
}

function traceFirst(ctx,path) {
  const trace=[];
  const object=ctx.Object, proto=ctx.Error.prototype;
  wrap(object,"getOwnPropertyDescriptor",(fn,self,args)=>{
    assert.equal(self,object,path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],proto,path);
    assert.equal(args[1],"stack",path);
    const value=Reflect.apply(fn,self,args);
    assert.equal(value,undefined,path);
    trace.push("missing");
    return value;
  });
  for (const name of ["sameValue","notSameValue","throws"]) {
    wrap(ctx.assert,name,()=>assert.fail("assert."+name+" reached in "+path));
  }
  return ()=>assert.deepEqual(trace,["missing"],path);
}


const testFailure={
  own:'Error: hasOwnProperty("stack") is false Expected SameValue(«true», «false») to be true',
  names:'Error: getOwnPropertyNames does not include "stack" Expected SameValue(«0», «-1») to be true',
  property:'Error.prototype.stack getter should be a function Expected SameValue(«"undefined"», «"function"») to be true'
};

function traceChecks(ctx,path,kind) {
  const log=[];
  if (kind==="property") {
    // The helper captures the descriptor intrinsic during initialization.
    // Trace its public interface and failing assertion, leaving the capture intact.
    wrap(ctx,"verifyPrimordialAccessorProperty",(fn,self,args)=>{
      assert.equal(args.length,4,path);
      assert.equal(args[0],ctx.Error.prototype,path);
      assert.equal(args[1],"stack",path);
      const {get,set}=args[2];
      assert.deepEqual([get.name,get.length,set.name,set.length,args[3].label],
        ["get stack",0,"set stack",1,"Error.prototype.stack"],path);
      log.push("verify");
      return Reflect.apply(fn,self,args);
    });
  } else if (kind==="names") {
    for (const name of ["keys","getOwnPropertyNames"]) {
      wrap(ctx.Object,name,(fn,self,args)=>{
        assert.equal(args.length,1,path);
        assert.equal(args[0],ctx.err,path);
        const answer=Reflect.apply(fn,self,args);
        assert.deepEqual([...answer],name==="keys"?[]:["stack","message"],path);
        log.push(name);
        return answer;
      });
    }
  }
  wrap(ctx.assert,"sameValue",(fn,self,args)=>{
    assert.equal(args.length,3,path);
    log.push([args[0],args[1]]);
    const result=Reflect.apply(fn,self,args);
    log.push("passed");
    return result;
  });
  return ()=>{
    const expected=kind==="property"?["verify",["undefined","function"]]:
      kind==="names"?["keys",[-1,-1],"passed","getOwnPropertyNames",[0,-1]]:[[true,false]];
    assert.deepEqual(log,expected,path);
  };
}

function missingOwn(ctx,script,path,spec,auxiliary) {
  const type=ctx.Test262Error;
  const [name,message]=stackAccessDiagnostic(spec.profile);
  assert.equal(name,"Test262Error",path);
  const done=auxiliary?traceChecks(ctx,path,spec.kind):undefined;
  assert.throws(()=>script.runInContext(ctx,{timeout:1000}),error=>
    !!error && Object.getPrototypeOf(error)===type.prototype && error.message===message,path);
  done?.();
  absent(ctx,path);
  if (spec.kind!=="property") {
    assert.equal(ctx.i,0,path);
    assert.equal(ctx.Ctor,ctx.Error,path);
    assert.equal(Object.getPrototypeOf(ctx.err),ctx.Error.prototype,path);
    const d=Object.getOwnPropertyDescriptor(ctx.err,"stack");
    assert.deepEqual([typeof d?.get,typeof d?.set,d?.enumerable,d?.configurable],
      ["function","function",false,true],path);
    assert.equal(ctx.err.message,"msg",path);
  }
}

function run(ctx,script,code,path,spec,auxiliary) {
  absent(ctx,path);
  if (Object.hasOwn(testFailure,spec.kind)) return missingOwn(ctx,script,path,spec,auxiliary);
  const type=ctx.TypeError;
  const [name,diagnostic]=stackAccessDiagnostic(spec.profile);
  assert.equal(name,"TypeError",path);
  const kind=spec.kind;
  const declaration="var "+kind+(code.includes("var "+kind+"A = Object.getOwnPropertyDescriptor(")?"A":"")+
    " = Object.getOwnPropertyDescriptor(Error.prototype, 'stack').";
  const i=code.indexOf(declaration+kind+";");
  assert.ok(i>=0,path);
  const line=code.slice(0,i).split("\n").length;
  const frame=path+":"+line;
  const column=i-code.lastIndexOf("\n",i-1)+declaration.length-1; // V8 points at the member access dot.
  const done=auxiliary?traceFirst(ctx,path):undefined;
  assert.throws(()=>script.runInContext(ctx,{timeout:1000}),error=>{
    if (!error||Object.getPrototypeOf(error)!==type.prototype||error.message!==diagnostic) return false;
    const lines=error.stack.split("\n");
    return lines[0]===frame && lines.includes("    at "+frame+":"+column);
  },path);
  done?.();
  absent(ctx,path);
}

export function observeStackAccessAbsent({row,source,profile},harness) {
  validateStackAccess(row,profile);
  const path=row.path, spec=cases.get(path);
  assert.equal(sha256(source),spec.sha256,path);
  for (const mode of row.modes) {
    const code=(mode==="strict"?'"use strict";\n':"")+source;
    const script=new Script(code,{filename:path});
    const plain=fresh(spec,harness), traced=fresh(spec,harness);
    assert.notEqual(plain.Error,traced.Error,path);
    // A missing accessor must stop before the cross-realm script's
    // createRealm call. These two guards admit no actual child realm.
    const cross=spec.features.includes("cross-realm");
    const checkPlain=cross?factoryHost(plain,0):undefined;
    const checkTrace=cross?factoryHost(traced,0):undefined;
    run(plain,script,code,path,spec,false);
    run(traced,script,code,path,spec,true);
    checkPlain?.();
    checkTrace?.();
  }
  return row.modes.length;
}
